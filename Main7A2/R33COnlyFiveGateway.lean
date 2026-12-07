import Main7A2.R33CBalancedTwoGateway
import Main7A2.AuditQuarticAllClosed

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

/-- R33C and R55 together leave only the weighted five-vertex payment. -/
theorem r33c_balanced_nonneg_of_five (hc : SevenCritical G)
    (hfive : FiveSupplementCapacity G) : ∀ v, 0 ≤ balancedCharge G v :=
  balancedCharge_nonneg G hc (fun _ h => four_charge_nonneg hc h) hfive

theorem r33c_no_two_of_five (hc : SevenCritical G)
    (hfive : FiveSupplementCapacity G)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r33c_no_two_of_balanced G hc (fun _ h => four_charge_nonneg hc h) hfive hexcess

theorem r33c_no_two_of_eighth_only (hc : SevenCritical G)
    (hfive : ∀ v, G.degree v = 5 →
      (CNeighbours G v).card / (8 : ℚ) ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r33c_no_two_of_five G hc (fiveSupplementCapacity_of_eighth G hfive) hexcess

end Main7A2
#print axioms Main7A2.r33c_balanced_nonneg_of_five
#print axioms Main7A2.r33c_no_two_of_five
#print axioms Main7A2.r33c_no_two_of_eighth_only
