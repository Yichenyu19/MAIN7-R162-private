import Main7A2.R48CFTwoQuartics
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2600000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r48c_F_two_private_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4)
    {v : V} (hv : G.degree v = 4) :
    (PrivateFourSlots G v).card = 2 := by
  classical
  have hQ := r48c_F_two_quartics G hc hS hF hall
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hQ
  have hp4 : G.degree p = 4 := (mem_degreeClass G p 4).1 (by rw [he]; simp)
  have hq4 : G.degree q = 4 := (mem_degreeClass G q 4).1 (by rw [he]; simp)
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hF,sum_empty,add_zero,he,sum_pair hpq] at hb
  have hp := r46c_no_five_all_full_margin G hc hS hF hp4 (hall p hp4)
  have hq := r46c_no_five_all_full_margin G hc hS hF hq4 (hall q hq4)
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hμ : clmzCharge G v = 1 := by
    have hh := (mem_degreeClass G v 4).2 hv
    rw [he,mem_insert,mem_singleton] at hh
    rcases hh with hh | hh
    · rw [hh]; linarith
    · rw [hh]; linarith
  have h := r45c_no_five_four_exact_charge G hc hS hF hv
  rw [hall v hv,hμ] at h
  have hh : ((PrivateFourSlots G v).card:ℚ) = 2 := by linarith
  exact_mod_cast hh

theorem r48c_F_two_shared_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4)
    {p q : V} (hpq : p ≠ q) (hQ : degreeClass G 4 = {p,q}) :
    (fullNeighbours G p ∩ fullNeighbours G q).card = 2 := by
  classical
  have hp4 : G.degree p = 4 := (mem_degreeClass G p 4).1 (by rw [hQ]; simp)
  have hq4 : G.degree q = 4 := (mem_degreeClass G q 4).1 (by rw [hQ]; simp)
  obtain ⟨_,_,_,hg⟩ := r48c_F_terminal G hc hS hF hall
  have he : PrivateFourSlots G p = fullNeighbours G p \ fullNeighbours G q := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwF,hL⟩ := mem_filter.mp hw
      refine mem_sdiff.mpr ⟨hwF,?_⟩
      intro hqF
      have epw := ((mem_fullNeighbours G p w).1 hwF).1
      have eqw := ((mem_fullNeighbours G q w).1 hqF).1
      have hsub : ({p,q}:Finset V) ⊆ lowHits G w := by
        intro u hu
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with h | h
        · rw [h]; exact (mem_lowHits G w p).2 ⟨epw.symm,by omega⟩
        · rw [h]; exact (mem_lowHits G w q).2 ⟨eqw.symm,by omega⟩
      have h := card_le_card hsub
      rw [card_pair hpq,hL] at h
      omega
    · intro hw
      obtain ⟨hpF,hqF⟩ := mem_sdiff.mp hw
      obtain ⟨epw,hw7⟩ := (mem_fullNeighbours G p w).1 hpF
      have hL : lowHits G w = {p} := by
        apply Subset.antisymm
        · intro u hu
          obtain ⟨ewu,hu5⟩ := (mem_lowHits G w u).1 hu
          have hmin := (r43c_ordinary_gateway G hc hS).2.2.2.1 u
          have hn3 : G.degree u ≠ 3 := by
            intro h
            have hm := (mem_degreeClass G u 3).2 h
            rw [hg] at hm
            simp at hm
          have hn5 : G.degree u ≠ 5 := by
            intro h
            have hm : u ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
            rw [hF] at hm
            simp at hm
          have hu4 : G.degree u = 4 := by omega
          have hm := (mem_degreeClass G u 4).2 hu4
          rw [hQ,mem_insert,mem_singleton] at hm
          rcases hm with h | h
          · exact mem_singleton.mpr h
          · exact False.elim (hqF ((mem_fullNeighbours G q w).2 ⟨by rw [← h]; exact ewu.symm,hw7⟩))
        · exact singleton_subset_iff.mpr ((mem_lowHits G w p).2 ⟨epw.symm,by omega⟩)
      exact mem_filter.mpr ⟨hpF,by rw [hL,card_singleton]⟩
  have hcP := r48c_F_two_private_exact G hc hS hF hall hp4
  rw [he] at hcP
  have h := card_sdiff_add_card_inter (fullNeighbours G p) (fullNeighbours G q)
  rw [hcP,hall p hp4] at h
  omega

end Main7A2
#print axioms Main7A2.r48c_F_two_private_exact
#print axioms Main7A2.r48c_F_two_shared_exact
