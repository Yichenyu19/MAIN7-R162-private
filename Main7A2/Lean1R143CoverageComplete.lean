import Main7A2.Lean1R143CoverageThree
import Main7A2.Lean0R143DoubleSixPairBridge

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem coverage_double_six_bound_proved
    (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    CoverageDoubleSixBound G := by
  intro x y hx hy hxy hind h6
  exact Main7A2.Lean0R143.double_six_pair_common_full_card_le_one
    hc hS hx hy hxy hind h6

/-- Complete physical coverage surplus for arbitrary isolated-five
subsets. Both the strong-arm exclusions and the double-six bound
are actual previously checked graph theorems, not assumptions. -/
theorem coverage_surplus_complete
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G))
    (hpos : B.Nonempty) :
    1 ≤ CoverageSurplus (G:=G) B ∧
      (2 ≤ B.card → (3/2:ℚ) ≤ CoverageSurplus (G:=G) B) := by
  classical
  have hn45 (x y : V) (hx : G.degree x = 5) (hy : G.degree y = 4) :
      ¬ G.Adj x y := fun e => r44c_no_tight45 G hc hS hy hx e.symm
  have hpair := coverage_double_six_bound_proved hc hS
  have hlarge (h : 2 ≤ B.card) : (3/2:ℚ) ≤ CoverageSurplus (G:=G) B :=
    coverage_surplus_ge_three_halves_of_two_isolated hc hS hn45 hpair hB h
  refine ⟨?_,hlarge⟩
  by_cases h : 2 ≤ B.card
  · linarith [hlarge h]
  · have hp := card_pos.mpr hpos
    obtain ⟨y,hy⟩ := card_eq_one.mp (show B.card = 1 by omega)
    have hyB : y ∈ B := by rw [hy]; simp
    have dy := (mem_filter.mp (isolatedFiveOwners_subset (G:=G) (hB hyB))).2
    have hiso := (mem_filter.mp (hB hyB)).2
    rw [hy]
    exact (singleton_coverage_margin_rigidity hc hS dy hiso).1

theorem coverage_surplus_ge_three_halves
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : B ⊆ IsolatedFiveOwners (G:=G))
    (hcard : 2 ≤ B.card) :
    (3/2:ℚ) ≤ CoverageSurplus (G:=G) B :=
  (coverage_surplus_complete hc hS hB (card_pos.mp (by omega))).2 hcard

end Main7A2.Lean1R143
#print axioms Main7A2.Lean0R143.double_six_pair_common_full_card_le_one
#print axioms Main7A2.Lean1R143.coverage_double_six_bound_proved
#print axioms Main7A2.Lean1R143.coverage_surplus_complete
#print axioms Main7A2.Lean1R143.coverage_surplus_ge_three_halves
#print axioms Main7A2.Lean1R143.singleton_coverage_margin_rigidity
