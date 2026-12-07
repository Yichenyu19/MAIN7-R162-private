import Main7A2.AuditFiveOwnerPayment

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 600000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every physical five-vertex has at least two full neighbours. -/
theorem five_full_count_ge_two_R41 (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 5) : 2 ≤ (fullNeighbours G x).card := by
  classical
  have hn : 0 < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx]
    decide
  obtain ⟨y,hy⟩ := card_pos.mp hn
  have e := (G.mem_neighborFinset x y).1 hy
  have h := hc.vizing_adjacency e
  have hmax := hc.max_degree_le y
  let F := (G.neighborFinset x).filter (fun w => G.degree w = 7 ∧ w ≠ y)
  change 8 ≤ G.degree y + F.card at h
  have hsub : F ⊆ fullNeighbours G x := by
    intro w hw
    obtain ⟨ha,h7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G x w).2 ⟨(G.mem_neighborFinset x w).1 ha,h7⟩
  have hh := card_le_card hsub
  by_cases hy7 : G.degree y = 7
  · have hm : y ∈ fullNeighbours G x := (mem_fullNeighbours G x y).2 ⟨e,hy7⟩
    have hsub' : F ⊆ (fullNeighbours G x).erase y := by
      intro w hw
      exact mem_erase.mpr ⟨(mem_filter.mp hw).2.2,hsub hw⟩
    have h' := card_le_card hsub'
    have he := card_erase_add_one hm
    omega
  · omega

/-- Exact structural reduction: if the five-neighbour capacity
fails, the true full-neighbour count is two or three. A degree-five
neighbour is excluded when the count is two, by VAL. -/
theorem five_capacity_failure_shape_R41 (hc : SevenCritical G)
    {x : V} (hx : G.degree x = 5)
    (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (hfail : (fullNeighbours G x).card +
      ((fullNeighbours G x).filter (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)).card < 4) :
    ( (fullNeighbours G x).card = 2 ∧
      ∀ w, G.Adj x w → G.degree w = 6 ∨ G.degree w = 7) ∨
      ((fullNeighbours G x).card = 3 ∧
      ∀ w ∈ fullNeighbours G x, 2 < (lowHits G w).card ∨ w ∈ clmzC G) := by
  classical
  have hmin := five_full_count_ge_two_R41 hc hx
  by_cases h2 : (fullNeighbours G x).card = 2
  · refine .inl ⟨h2,?_⟩
    intro w e
    have hsum := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le w
    have h4' := h4 w e
    have h5 : G.degree w ≠ 5 := by
      intro hw
      have hval := hc.vizing_adjacency e
      let F := (G.neighborFinset x).filter (fun z => G.degree z = 7 ∧ z ≠ w)
      change 8 ≤ G.degree w + F.card at hval
      have hsub : F ⊆ fullNeighbours G x := by
        intro z hz
        obtain ⟨ha,h7,_⟩ := mem_filter.mp hz
        exact (mem_fullNeighbours G x z).2 ⟨(G.mem_neighborFinset x z).1 ha,h7⟩
      have h := card_le_card hsub
      omega
    omega
  · have h3 : (fullNeighbours G x).card = 3 := by omega
    refine .inr ⟨h3,?_⟩
    intro w hw
    by_contra! hn
    have hm : w ∈ (fullNeighbours G x).filter (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G) :=
      mem_filter.mpr ⟨hw,hn.1,hn.2⟩
    have hp := card_pos.mpr (show ((fullNeighbours G x).filter
      (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)).Nonempty from ⟨w,hm⟩)
    omega

/-- In the C5 branch the other-vertex nonnegativity condition
needs only the quartic nonnegativity contract. -/
theorem C5_other_nonneg_of_four_R41 (hc : SevenCritical G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (v : V) (hC : v ∉ clmzC G) (hZ : v ∉ ActualClean G)
    (h5 : G.degree v ≠ 5) : 0 ≤ clmzCharge G v := by
  classical
  have hmin := critical_min_degree_two G hc v
  have hmax := hc.max_degree_le v
  have hcases : G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨
      G.degree v = 6 ∨ G.degree v = 7 := by omega
  rcases hcases with h2 | h3 | h4 | h6 | h7
  · rw [clmzCharge_two_zero G hc h2]
  · rw [clmzCharge_three_zero G hc h3]
  · exact hfour v h4
  · exact clmzCharge_six_not_B_nonneg G h6 (by rw [hB]; simp)
  · exact ordinary_full_nonneg G hc h7 (by rw [hA]; simp) hC

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.five_full_count_ge_two_R41
#print axioms Main7A2.AuditSpecial.five_capacity_failure_shape_R41
#print axioms Main7A2.AuditSpecial.C5_other_nonneg_of_four_R41
