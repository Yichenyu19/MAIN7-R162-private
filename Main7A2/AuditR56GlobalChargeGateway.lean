import Main7A2.AuditFivePaymentAllClosed
import Main7A2.R31CParentChargeClosed
import Main7A2.AuditC5TwoThreeGate
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No local five-capacity contract remains. -/
theorem five_weighted_capacity_all (hc : SevenCritical G) : FiveWeightedCapacity G := by
  classical
  intro y hy h4
  have hpay := five_payment_all hc hy
  have he := five_weighted_capacity_identity_R42 hc hy h4
  have hq : (12:ℚ) ≤ 3*((fullNeighbours G y).card:ℚ) +
      3*((GoodFiveSlots G y).card:ℚ) + ((MidFiveSlots G y).card:ℚ) := by linarith
  exact_mod_cast hq

/-- The R31C interface now needs only B/C special-centre charge. -/
theorem all_charge_nonneg_of_special (hc : SevenCritical G)
    (hB : ∀ v ∈ clmzB G, 0 ≤ clmzCharge G v)
    (hC : ∀ v ∈ clmzC G, 0 ≤ clmzCharge G v) :
    ∀ v, 0 ≤ clmzCharge G v :=
  r31c_nonneg_of_residual G hc (fun _ h => four_charge_nonneg hc h)
    (fun _ h => five_charge_nonneg hc h) hB hC

theorem no_two_of_special_charge (hc : SevenCritical G)
    (hB : ∀ v ∈ clmzB G, 0 ≤ clmzCharge G v)
    (hC : ∀ v ∈ clmzC G, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r31c_no_two_of_residual G hc (fun _ h => four_charge_nonneg hc h)
    (fun _ h => five_charge_nonneg hc h) hB hC hexcess

/-- Eliminate the payment premise of the physical C5 numerical
gateway while retaining exactly its cubic receiver premise. -/
theorem C5_two_or_three_clean_closed_pay (hc : SevenCritical G)
    (h5 : AllC5 G) (hC : (clmzC G).Nonempty)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (L : Finset V) (g : ℕ) (hCL : Disjoint (clmzC G) L)
    (hL7 : ∀ y ∈ L, G.degree y = 7)
    (hLrecv : ∀ y ∈ L, 1 ≤ neighboursIn G
      (ActualClean G ∪ ActualFiveReceivers G) y)
    (hLcard : L.card = 2*(clmzC G).card + 3*g) :
    let k := (clmzC G).card
    let z := (ActualClean G).card
    let p := (ActualFiveReceivers G).card
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 7 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ g = 0) := by
  apply C5_two_or_three_clean_gate hc h5 hC L g hCL hL7 hLrecv hLcard
  have h := C5_budget_closed hc h5 hA hB hS
  omega

/-- In the three-clean equality region, zero slack and the exact
weighted signature now have no local four- or five-payment premise. -/
theorem C5_equality_weighted_structure_closed (hc : SevenCritical G)
    (h5 : AllC5 G) (hA : parentSet G = ∅) (hB : clmzB G = ∅)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 3)
    (hk : (clmzC G).card = 4) (hp : (ActualFiveReceivers G).card = 0)
    {v : V} (hv : G.degree v = 5) :
    (∀ w, G.Adj v w → G.degree w ≠ 4) ∧
    3*(fullNeighbours G v).card + 3*(GoodFiveSlots G v).card +
      (MidFiveSlots G v).card = 12 :=
  C5_equality_weighted_structure hc h5 hA hB hS
    (fun _ hv => four_charge_nonneg hc hv) (five_weighted_capacity_all hc) hz hk hp hv

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_weighted_capacity_all
#print axioms Main7A2.AuditSpecial.all_charge_nonneg_of_special
#print axioms Main7A2.AuditSpecial.no_two_of_special_charge
#print axioms Main7A2.AuditSpecial.C5_two_or_three_clean_closed_pay
#print axioms Main7A2.AuditSpecial.C5_equality_weighted_structure_closed
