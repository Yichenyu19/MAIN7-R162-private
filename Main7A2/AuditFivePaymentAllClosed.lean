import Main7A2.AuditFiveFiveRetainedCapacity
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- General five-five payment capacity: no global clean-count or
special-centre structure assumption. -/
theorem five_five_weighted_capacity (hc : SevenCritical G)
    {x y : V} (exy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (h4 : ∀ v, G.Adj y v → G.degree v ≠ 4) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  let F := fullNeighbours G y
  have hF : 3 ≤ F.card := by
    have hv := hc.vizing_adjacency exy.symm
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + A.card at hv
    have hs : A ⊆ F := by
      intro w hw
      obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
    have hh := card_le_card hs
    omega
  change 12 ≤ 3*F.card + 3*(GoodFiveSlots G y).card + (MidFiveSlots G y).card
  by_cases hF4 : 4 ≤ F.card
  · omega
  have hF3 : F.card = 3 := by omega
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hcard : (insert x F).card = 4 := by rw [card_insert_of_notMem hxF,hF3]
  obtain ⟨s,hsN,hsnot⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x F).card < (G.neighborFinset y).card by
      rw [hcard,SimpleGraph.card_neighborFinset_eq_degree,hy]; decide)
  have eys := (G.mem_neighborFinset y s).1 hsN
  have hsx : s ≠ x := fun h => hsnot (by simp [h])
  have hsF : s ∉ F := fun h => hsnot (mem_insert_of_mem h)
  have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨eys,h⟩)
  have hs4 := h4 s eys
  have hsum := critical_adj_degree_sum G hc eys
  have hmax := hc.max_degree_le s
  have hcase : G.degree s = 5 ∨ G.degree s = 6 := by omega
  let R : FiveFiveRoot G x y := ⟨exy,hx,hy⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour exy
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hc' : c ∈ commonPresent φ := by rw [hcR]; simp
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have hl_or : φ.colour l = c ∨ G.degree s = 6 := by
    rcases hcase with hs5 | hs6
    · exact .inl (five_five_other_low_stem hc exy hx hy (by omega) hsx φ c
        (mem_filter.mp hc').2.1 (mem_filter.mp hc').2.2 l)
    · exact .inr hs6
  by_cases hl : φ.colour l = c
  · apply R.three_retained_capacity hc φ hc' hF
    intro w hw
    obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
    have hws : w ≠ s := by intro h; rw [h] at hw7; exact hs7 hw7
    have f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    exact ⟨f,fun h => φ.proper f l hws (h.trans hl.symm)⟩
  · exact R.two_retained_six_capacity hc φ hc' hF (hl_or.resolve_left hl) l hl

theorem five_five_payment (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_cases h4 : ∃ u, G.Adj u y ∧ G.degree u = 4
  · obtain ⟨u,eu,hu⟩ := h4
    exact five_payment_tight_45 hc hu hy eu
  · have hn : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
      intro v ev hv
      exact h4 ⟨v,ev.symm,hv⟩
    exact five_payment_of_weighted_capacity_R42 hc hy hn (five_five_weighted_capacity hc e hx hy hn)

/-- The adjusted payment bound for every genuine degree-five
vertex, with no global hypothesis on special centres. -/
theorem five_payment_all (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_cases h : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h
    exact five_five_payment hc e hx hy
  · exact five_no_five_neighbour_payment hc hy (fun v ev hv => h ⟨v,ev.symm,hv⟩)

theorem five_charge_nonneg (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) : 0 ≤ clmzCharge G y := by
  have h := five_payment_all hc hy
  have hC : 0 ≤ ((CNeighbours G y).card : ℚ)/8 := by positivity
  have hP : 0 ≤ ((PNeighbours G y).card : ℚ)/2 := by positivity
  linarith

theorem aggregate_five_payment_all (hc : SevenCritical G) (h5 : AllC5 G) :
    ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ FiveVertices G, clmzCharge G v :=
  aggregate_five_payment hc h5 (fun _ hv => five_payment_all hc hv)

theorem C5_budget_closed (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2) :
    4*(ActualClean G).card + 2*(ActualFiveReceivers G).card ≤ 8+(clmzC G).card := by
  have h := C5_budget_of_five_payment hc h5 hA hB hS (aggregate_five_payment_all hc h5)
    (C5_other_nonneg_of_four_R41 hc hA hB (fun _ hv => four_charge_nonneg hc hv))
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_weighted_capacity
#print axioms Main7A2.AuditSpecial.five_five_payment
#print axioms Main7A2.AuditSpecial.five_payment_all
#print axioms Main7A2.AuditSpecial.five_charge_nonneg
#print axioms Main7A2.AuditSpecial.aggregate_five_payment_all
#print axioms Main7A2.AuditSpecial.C5_budget_closed
