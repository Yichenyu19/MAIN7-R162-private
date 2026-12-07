import Main7A2.AuditR56GlobalChargeGateway
import Main7A2.R33COnlyFiveGateway
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R56 pays the last R33C balanced-charge contract. -/
theorem five_supplement_capacity_closed (hc : SevenCritical G) :
    FiveSupplementCapacity G := by
  apply fiveSupplementCapacity_of_eighth G
  intro v hv
  have h := five_payment_all hc hv
  have hp : 0 ≤ ((PNeighbours G v).card : ℚ)/2 := by positivity
  linarith

/-- Unconditional nonnegativity in the globally conserved
balanced charging, including all genuine B and C centres. -/
theorem balanced_charge_all_nonneg (hc : SevenCritical G) :
    ∀ v, 0 ≤ balancedCharge G v :=
  r33c_balanced_nonneg_of_five G hc (five_supplement_capacity_closed hc)

/-- All two-vertices are ruled out at excess at most two,
without any additional colouring or charge premise. -/
theorem no_two_at_low_excess (hc : SevenCritical G)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r33c_no_two_of_five G hc (five_supplement_capacity_closed hc) hexcess

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_supplement_capacity_closed
#print axioms Main7A2.AuditSpecial.balanced_charge_all_nonneg
#print axioms Main7A2.AuditSpecial.no_two_at_low_excess
