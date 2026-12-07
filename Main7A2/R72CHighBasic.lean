import Main7A2.R72CNineColourTable
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def HighFiveContact (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) : Prop :=
  G.degree q=7 ∧ neighboursIn G (degreeClass G 7) q=3 ∧
    ∃ b, G.Adj q b ∧ G.degree b=5

theorem r72c_full_class_count (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    (degreeClass G 7).card=(degreeClass G 5).card+2 := by
  have h := (r51c_min_five_profile G hc hS hmin).1
  have he : FiveVertices G=degreeClass G 5 := by ext v; simp [FiveVertices,degreeClass]
  rwa [he] at h

theorem r72c_full_row_self_cap {q : V} (hq : G.degree q=7) :
    neighboursIn G (degreeClass G 7) q + 1 ≤ ((degreeClass G 7).card:ℤ) :=
  r77_nin_self_le (degreeClass G 7) ((mem_degreeClass G q 7).2 hq)

theorem r72c_five_contact_full_three (hc : SevenCritical G) {q b : V}
    (e : G.Adj q b) (hb : G.degree b=5) :
    3 ≤ neighboursIn G (degreeClass G 7) q := by
  have h := full_count_val G hc e
  rw [hb] at h
  omega

theorem r72c_five_count_ge_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) : 2 ≤ (degreeClass G 5).card := by
  classical
  obtain ⟨_,_,ha⟩ := r51c_min_five_profile G hc hS hmin
  obtain ⟨b,hb⟩ := ha
  have hb5 := (mem_filter.mp hb).2
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (fullNeighbours G b).card by
    have h := five_full_count_ge_two_R41 hc hb5
    omega)
  obtain ⟨e,hq7⟩ := (mem_fullNeighbours G b q).1 hq
  have hthree := r72c_five_contact_full_three hc e.symm hb5
  have hcap := r72c_full_row_self_cap hq7
  have hcard := r72c_full_class_count hc hS hmin
  omega

/-- With three five-owners, any missing edge in the five-element
full class gives the required high vertex. -/
theorem r72c_three_fives_high_or_clique (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=3) :
    (∃ q, HighFiveContact G q) ∨
      ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r := by
  classical
  by_cases h : ∀ q r, G.degree q=7 → G.degree r=7 → q≠r → G.Adj q r
  · exact Or.inr h
  left
  push Not at h
  obtain ⟨q,r,hq,hr,hne,he⟩ := h
  have hQ := r72c_full_class_count hc hS hmin
  let Q := degreeClass G 7
  change Q.card=(degreeClass G 5).card+2 at hQ
  have hQc : Q.card=5 := by omega
  have hqQ := (mem_degreeClass G q 7).2 hq
  have hrQ := (mem_degreeClass G r 7).2 hr
  have hbound (v w : V) (hv : v ∈ Q) (hw : w ∈ Q) (hne : v≠w)
      (hn : ¬ G.Adj v w) : neighboursIn G Q v ≤ 3 := by
    rw [r35c_neighboursIn_card]
    have hs : Q.filter (G.Adj v) ⊆ (Q.erase v).erase w := by
      intro u hu
      obtain ⟨huQ,e⟩ := mem_filter.mp hu
      exact mem_erase.mpr ⟨fun h => hn (h ▸ e),mem_erase.mpr ⟨e.ne.symm,huQ⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hw⟩),card_erase_of_mem hv,hQc] at hc
    omega
  have hqcap := hbound q r hqQ hrQ hne he
  have hrcap := hbound r q hrQ hqQ hne.symm (fun e => he e.symm)
  have hclean := (r51c_min_five_profile G hc hS hmin).2.1
  have hcontact (v : V) (hv : G.degree v=7) (hcap : neighboursIn G Q v≤3)
      (hn : v ∉ ActualClean G) : HighFiveContact G v := by
    have hL : (lowHits G v).Nonempty := by
      by_contra hn'
      have he : (lowHits G v).card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn')
      exact hn (mem_filter.mpr ⟨mem_univ _,hv,he⟩)
    obtain ⟨b,hb⟩ := hL
    obtain ⟨e,hb5⟩ := (mem_lowHits G v b).1 hb
    have hminb := hmin b
    have hb' : G.degree b=5 := by omega
    have hh := r72c_five_contact_full_three hc e hb'
    change 3 ≤ neighboursIn G Q v at hh
    exact ⟨hv,by change neighboursIn G Q v=3; omega, b,e,hb'⟩
  by_cases hqC : q ∈ ActualClean G
  · have hrC : r ∉ ActualClean G := by
      intro hrC
      have hs : ({q,r}:Finset V) ⊆ ActualClean G := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact hqC
        · exact (mem_singleton.mp hv).symm ▸ hrC
      have hh := card_le_card hs
      rw [card_pair hne] at hh
      omega
    exact ⟨r,hcontact r hr hrcap hrC⟩
  · exact ⟨q,hcontact q hq hqcap hqC⟩

end Main7A2
#print axioms Main7A2.r72c_five_count_ge_two
#print axioms Main7A2.r72c_three_fives_high_or_clique
