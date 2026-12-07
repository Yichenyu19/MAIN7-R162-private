import Main7A2.R72CHighBasic
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The nonclean full rows are universal if the original full class has size four. -/
theorem r72c_two_five_full_clique (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=2) :
    ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r := by
  classical
  intro q r hq hr hne
  by_contra hno
  let Q := degreeClass G 7
  have hQ := r72c_full_class_count hc hS hmin
  change Q.card=(degreeClass G 5).card+2 at hQ
  have hQc : Q.card=4 := by omega
  have hbound (v w : V) (hv : v ∈ Q) (hw : w ∈ Q) (hne : v≠w)
      (hn : ¬ G.Adj v w) : neighboursIn G Q v ≤ 2 := by
    rw [r35c_neighboursIn_card]
    have hs : Q.filter (G.Adj v) ⊆ (Q.erase v).erase w := by
      intro u hu
      obtain ⟨huQ,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨fun h => hn (h ▸ e),mem_erase.mpr ⟨e.ne.symm,huQ⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hw⟩),card_erase_of_mem hv,hQc] at hc
    omega
  have hclean (v : V) (hv : G.degree v=7) (hcap : neighboursIn G Q v≤2) :
      v ∈ ActualClean G := by
    refine mem_filter.mpr ⟨mem_univ _,hv,?_⟩
    by_contra hz
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (lowHits G v).card by omega)
    obtain ⟨e,hb5⟩ := (mem_lowHits G v b).1 hb
    have hm := hmin b
    have hf := r72c_five_contact_full_three hc e (by omega : G.degree b=5)
    change 3 ≤ neighboursIn G Q v at hf
    omega
  have hqQ := (mem_degreeClass G q 7).2 hq
  have hrQ := (mem_degreeClass G r 7).2 hr
  have hqC := hclean q hq (hbound q r hqQ hrQ hne hno)
  have hrC := hclean r hr (hbound r q hrQ hqQ hne.symm (fun e => hno e.symm))
  have hs : ({q,r}:Finset V) ⊆ ActualClean G := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hqC
    · exact (mem_singleton.mp hv).symm ▸ hrC
  have hh := card_le_card hs
  rw [card_pair hne] at hh
  have h := (r51c_min_five_profile G hc hS hmin).2.1
  omega

/-- Exact layer incidence from the physical degree partition. -/
theorem r72c_layer_incidence (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (d : ℕ) :
    edgesBetween G (degreeClass G d) (degreeClass G 5) +
    edgesBetween G (degreeClass G d) (degreeClass G 6) +
    edgesBetween G (degreeClass G d) (degreeClass G 7) =
      (d:ℤ)*((degreeClass G d).card:ℤ) := by
  unfold edgesBetween
  rw [← sum_add_distrib,← sum_add_distrib]
  calc
    _ = ∑ _v ∈ degreeClass G d, (d:ℤ) := by
      apply sum_congr rfl
      intro v hv
      have h := r57c_min_five_partition hc hmin v
      rw [(mem_degreeClass G v d).1 hv] at h
      exact h
    _ = _ := by simp [mul_comm]

theorem r72c_clique_full_rows {G : SimpleGraph V} [DecidableRel G.Adj]
    (hclique : ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r) :
    ∀ q ∈ degreeClass G 7, neighboursIn G (degreeClass G 7) q =
      ((degreeClass G 7).card:ℤ)-1 := by
  classical
  intro q hq
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 7).filter (G.Adj q)=(degreeClass G 7).erase q := by
    ext v
    rw [mem_filter,mem_erase]
    exact ⟨fun ⟨h,e⟩ => ⟨e.ne.symm,h⟩,
      fun ⟨hne,h⟩ => ⟨h,hclique q v ((mem_degreeClass G q 7).1 hq)
        ((mem_degreeClass G v 7).1 h) hne.symm⟩⟩
  rw [he,card_erase_of_mem hq]
  have h := card_pos.mpr (show (degreeClass G 7).Nonempty from ⟨q,hq⟩)
  omega

/-- With two five-vertices in the odd branch the order is nine
and a high contact exists. This includes the original paper's
exceptional (a,w)=(2,3) precondition for reserve matching. -/
theorem r72c_two_five_odd_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=2)
    (hodd : Odd (Fintype.card V)) :
    (degreeClass G 6).card=3 ∧ Fintype.card V=9 ∧ ∃ q, HighFiveContact G q := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  have hQ := r72c_full_class_count hc hS hmin
  change A.card=2 at ha
  change Q.card=A.card+2 at hQ
  have hQc : Q.card=4 := by omega
  have hclique := r72c_two_five_full_clique hc hS hmin ha
  have hrows := r72c_clique_full_rows hclique
  have hQQ : edgesBetween G Q Q=12 := by
    unfold edgesBetween
    calc
      _ = ∑ _q ∈ Q, (3:ℤ) := by
        apply sum_congr rfl
        intro q hq
        have h := hrows q hq
        change neighboursIn G Q q=(Q.card:ℤ)-1 at h
        omega
      _ = _ := by simp [hQc]
  have hA := r72c_layer_incidence hc hmin 5
  change edgesBetween G A A+edgesBetween G A W+edgesBetween G A Q=5*(A.card:ℤ) at hA
  have hqI := r72c_layer_incidence hc hmin 7
  change edgesBetween G Q A+edgesBetween G Q W+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
  rw [edgesBetween_comm G Q A,edgesBetween_comm G Q W,hQQ] at hqI
  have hgood := r68c_nearGoodFiveFive_proved hc
  have hpair := (r64c_paired_five_incidence hc hS hmin hgood).1
  change edgesBetween G A A=(D.card:ℤ) at hpair
  have hj := r64c_five_six_total_bound hc hS hmin hgood
  change edgesBetween G A W≤3*(A.card:ℤ)-2*(D.card:ℤ) at hj
  have hjR := (r63c_min_five_joint_load hc hS hmin hgood).1
  change edgesBetween G A W≤2*(R.card:ℤ) at hjR
  have hi := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ)+(R.card:ℤ)≤edgesBetween G W Q at hi
  have hw4 : W.card≤4 := by omega
  have ho := r57c_min_five_order hc hS hmin
  change Fintype.card V=2*A.card+2+W.card at ho
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<Q.card by omega)
  have hq7 := (mem_degreeClass G q 7).1 hq
  have hn8 : 8≤Fintype.card V := by
    have h := r77_nin_self_le (G := G) (univ : Finset V) (mem_univ q)
    rw [neighboursIn_univ,hq7,card_univ] at h
    omega
  obtain ⟨k,hk⟩ := hodd
  have hw3 : W.card=3 := by omega
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<A.card by omega)
  have hb5 := (mem_degreeClass G b 5).1 hb
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (fullNeighbours G b).card by
    have h := five_full_count_ge_two_R41 hc hb5
    omega)
  obtain ⟨es,hs7⟩ := (mem_fullNeighbours G b s).1 hs
  have hsQ := (mem_degreeClass G s 7).2 hs7
  have h := hrows s hsQ
  change neighboursIn G Q s=(Q.card:ℤ)-1 at h
  refine ⟨hw3,by omega,s,hs7,?_,b,es.symm,hb5⟩
  change neighboursIn G Q s=3
  omega

end Main7A2
#print axioms Main7A2.r72c_two_five_full_clique
#print axioms Main7A2.r72c_layer_incidence
#print axioms Main7A2.r72c_clique_full_rows
#print axioms Main7A2.r72c_two_five_odd_profile
