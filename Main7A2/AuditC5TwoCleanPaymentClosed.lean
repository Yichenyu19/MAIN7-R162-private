import Main7A2.AuditFiveNoFivePayment
import Main7A2.AuditC5WeightedSlack
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The actual aggregate five-payment contract no longer has
a local capacity hypothesis in the two-clean C5 region. -/
theorem C5_two_clean_aggregate_five_payment (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) :
    ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ FiveVertices G, clmzCharge G v :=
  aggregate_five_payment hc h5 (two_clean_all_five_payment hc h5 hz)

/-- The only residual charge hypothesis of the two-clean C5
budget is nonnegativity at physical quartic vertices. -/
theorem C5_two_clean_budget_of_four (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hz : (ActualClean G).card = 2)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v) :
    2 * (ActualFiveReceivers G).card ≤ (clmzC G).card := by
  have h := C5_budget_of_five_payment hc h5 hA hB hS
    (C5_two_clean_aggregate_five_payment hc h5 hz)
    (C5_other_nonneg_of_four_R41 hc hA hB hfour)
  rw [hz] at h
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.C5_two_clean_aggregate_five_payment
#print axioms Main7A2.AuditSpecial.C5_two_clean_budget_of_four
