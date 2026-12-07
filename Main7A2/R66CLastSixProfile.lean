import Main7A2.R65CMinFiveEvenGate
import Main7A2.AuditR88TwoProjectionLoss
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each owner in the last residue has exactly one six leg. -/
theorem r66c_last_owner_one_six (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card=5) (hd : (PairedFive G).card=2)
    (hw : (degreeClass G 6).card ≤ 4)
    {x y : V} (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    ∀ v ∈ degreeClass G 5, neighboursIn G (degreeClass G 6) v = 1 := by
  classical
  obtain ⟨hD,hEq,hB,_,hT,_,_⟩ := r65c_five_owner_support_pool hc hS hmin hgood ha hd e hx hy
  have hlong := r65c_five_owner_all_long hc hS hmin hgood ha hd hw e hx hy
  intro v hv
  have hv5 := (mem_degreeClass G v 5).1 hv
  have hp := r57c_min_five_partition hc hmin v
  rw [hv5] at hp
  by_cases h : v ∈ PairedFive G
  · have hpair : v=x ∨ v=y := by simpa [hD] using h
    have hF : (fullNeighbours G v).card=3 := by
      rcases hpair with rfl | rfl
      · rw [hEq,hB]
      · exact hB
    have hQ : neighboursIn G (degreeClass G 7) v=3 := by
      rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
      exact_mod_cast hF
    obtain ⟨_,u,ev,hu⟩ := mem_filter.mp h
    have hA : (degreeClass G 5).filter (G.Adj v) = {u} := by
      ext w
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hw,ew⟩
        exact r63c_five_induced_matching hc hS hmin hgood
          ((mem_degreeClass G w 5).1 hw) hv5 hu ew ev
      · rintro rfl
        exact ⟨(mem_degreeClass G _ 5).2 hu,ev⟩
    have hA1 : neighboursIn G (degreeClass G 5) v=1 := by rw [r35c_neighboursIn_card,hA,card_singleton]; norm_num
    omega
  · have hF := congrArg Finset.card (hlong v (mem_sdiff.mpr ⟨hv,h⟩))
    rw [hT] at hF
    have hQ : neighboursIn G (degreeClass G 7) v=4 := by
      rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
      exact_mod_cast hF
    have hA : (degreeClass G 5).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact h (mem_filter.mpr ⟨hv,u,(mem_filter.mp hu).2,(mem_degreeClass G u 5).1 (mem_filter.mp hu).1⟩)
    have hA0 : neighboursIn G (degreeClass G 5) v=0 := by rw [r35c_neighboursIn_card,hA]; simp
    omega

/-- The exact six-side incidence follows from the handshake
parity and the marked-row lower bound. -/
theorem r66c_last_six_three_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card=5) (hd : (PairedFive G).card=2)
    (hw : (degreeClass G 6).card=3) (hz : (ActualClean G).card=0)
    {x y : V} (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    ∀ v ∈ degreeClass G 6, (fullNeighbours G v).card=3 := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  have hJ : J=5 := by
    change edgesBetween G A W=5
    unfold edgesBetween
    rw [sum_congr rfl (r66c_last_owner_one_six hc hS hmin hgood ha hd (by omega) e hx hy)]
    simp [A,ha]
  have hR := (r63c_min_five_joint_load hc hS hmin hgood).1
  change J ≤ 2*(R.card:ℤ) at hR
  have hRW : R ⊆ W := filter_subset _ _
  have hRc := card_le_card hRW
  change W.card=3 at hw
  have hR3 : R.card=3 := by omega
  have hReq : R=W := eq_of_subset_of_card_le hRW (by omega)
  have hlo := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ)+(R.card:ℤ) ≤ I at hlo
  have hhi := r57c_min_five_joint_incidence hc hS hmin
  change I ≤ J+8-(A.card:ℤ)+(ActualClean G).card+edgesBetween G A A at hhi
  have hAA := (r64c_paired_five_incidence hc hS hmin hgood).1
  change edgesBetween G A A = (PairedFive G).card at hAA
  change A.card=5 at ha
  have hsum : edgesBetween G W A+edgesBetween G W W+edgesBetween G W Q=6*(W.card:ℤ) := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _v ∈ W, (6:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have h := r57c_min_five_partition hc hmin v
        rw [(mem_degreeClass G v 6).1 hv] at h
        exact h
      _ = _ := by simp [mul_comm]
  rw [edgesBetween_comm G W A] at hsum
  change J+edgesBetween G W W+I=6*(W.card:ℤ) at hsum
  have hev := Main7A2.sum_neighboursIn_eq_two_induced_edges G W
  change edgesBetween G W W = _ at hev
  have hI9 : I=9 := by omega
  have hpoint (v : V) (hv : v ∈ W) : (3:ℤ) ≤ neighboursIn G Q v := by
    have hvR : v ∈ R := hReq.symm ▸ hv
    obtain ⟨_,a,ha,e⟩ := mem_filter.mp hvR
    have h := full_count_val G hc e
    change 8 ≤ (G.degree a:ℤ)+neighboursIn G Q v at h
    have ha5 := (mem_degreeClass G a 5).1 ha
    omega
  intro v hv
  change v ∈ W at hv
  have hh := sum_le_sum (s := W.erase v) (fun u hu => hpoint u (mem_erase.mp hu).2)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hw] at hh
  norm_num at hh
  have hsplit := sum_erase_add (f := fun u => neighboursIn G Q u) (a := v) W hv
  change (∑ u ∈ W.erase v,neighboursIn G Q u)+neighboursIn G Q v=I at hsplit
  have hvQ : neighboursIn G Q v=3 := by have := hpoint v hv; omega
  rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter] at hvQ
  exact_mod_cast hvQ

end Main7A2
#print axioms Main7A2.r66c_last_owner_one_six
#print axioms Main7A2.r66c_last_six_three_full
