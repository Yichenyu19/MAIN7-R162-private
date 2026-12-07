import Main7A2.R51CExactOrdinaryProfile
open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Exact remaining counterexample interface for the paper.
No matching or density theorem is assumed here. -/
theorem r51c_remaining_counterexample (hc : SevenCritical G)
    (hbad : edgeCount G < 3 * vertexCount (V := V) + 2) :
    defectSum G = 2 ∧
    (∀ v, 3 ≤ G.degree v) ∧
    (FiveVertices G).Nonempty ∧
    (degreeClass G 3).card ≤ 3 ∧
    (ActualClean G).card ≤ 1 ∧
    (∀ p, G.degree p = 4 → ∀ v, G.Adj p v → G.degree v = 7) ∧
    (degreeClass G 7).card =
      3*(degreeClass G 3).card + 2*(degreeClass G 4).card + (FiveVertices G).card + 2 := by
  have hh := defect_lt_four_of_counterexample G hbad
  obtain ⟨t,ht⟩ := defectSum_even G
  have hS : defectSum G ≤ 2 := by omega
  obtain ⟨y,hy⟩ := r51c_five_exists G hc hS
  exact ⟨r51c_excess_two G hc hS,(r43c_ordinary_gateway G hc hS).2.2.2.1,
    ⟨y,hy⟩,r74_ordinary_cubic_le_three hc hS,
    r43c_ordinary_five_clean_le_one G hc hS (mem_filter.mp hy).2,
    fun p hp => r51c_quartic_all_full G hc hS hp,
    r51c_full_degree_count G hc hS⟩

/-- Direct manuscript statement in the already closed no-five domain. -/
theorem r51c_no_five_edge_bound (hc : SevenCritical G)
    (hF : FiveVertices G = ∅) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply edge_bound_of_defect_ge_four G
  by_contra hn
  obtain ⟨t,ht⟩ := defectSum_even G
  exact r50c_no_five_closed G hc (by omega) hF

end Main7A2
#print axioms Main7A2.r51c_remaining_counterexample
#print axioms Main7A2.r51c_no_five_edge_bound
