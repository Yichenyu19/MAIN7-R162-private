import Main7A2.Lean1R143HighCountPrivate

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The high-count cubic tail is excluded directly by the global
private-receiver bound, without classifying any cubic palette. -/
theorem high_count_no_quartic_no_cubic (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 4 ≤ (FiveVertices G).card) (hk : degreeClass G 4 = ∅) :
    degreeClass G 3 = ∅ := by
  have hp := high_count_total_private_le_one hc hS hind hA
  have hs := independent_sigma_ge_three_halves hc hS hind (by omega)
  have hb := r97_exact_ordinary_budget hc hS
  have hN : PrivateQuarticSupports G = ∅ := by
    have hi := r97_quartic_incidence hc hS
    rw [hk,card_empty] at hi
    have hn : (PrivateQuarticSupports G).card = 0 := by omega
    exact card_eq_zero.mp hn
  have hz : ActualClean G = ∅ := by
    rw [hN,card_empty] at hb
    have hh : ((ActualClean G).card:ℚ) ≤ 1/2 := by linarith
    have h0 : (ActualClean G).card = 0 := by
      by_contra hn
      have h1 : (1:ℚ) ≤ (ActualClean G).card := by
        exact_mod_cast (show 1 ≤ (ActualClean G).card by omega)
      linarith
    exact card_eq_zero.mp h0
  exact card_eq_zero.mp (r99_no_cubic_single_private_five hc hS hz hN hp)

theorem high_count_no_quartic_min_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 4 ≤ (FiveVertices G).card) (hk : degreeClass G 4 = ∅) :
    ∀ v, 5 ≤ G.degree v := by
  have hg := high_count_no_quartic_no_cubic hc hS hind hA hk
  intro v
  have hmin := r68_ordinary_min_degree hc hS v
  by_contra hn
  have hh : G.degree v=3 ∨ G.degree v=4 := by omega
  rcases hh with hh|hh
  · have hv := (mem_degreeClass G v 3).2 hh
    rw [hg] at hv
    exact notMem_empty v hv
  · have hv := (mem_degreeClass G v 4).2 hh
    rw [hk] at hv
    exact notMem_empty v hv

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.high_count_no_quartic_no_cubic
#print axioms Main7A2.Lean1R143.high_count_no_quartic_min_five
