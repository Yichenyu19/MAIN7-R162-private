import Main7A2.AuditC5AggregateCharge
import Main7A2.AuditC5TwoThreeGate

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R40 C5 alternative: exact physical counts and actual CLMZ
payments reduce the remaining domain to two explicit clean-count
cases. The upstream five-payment and private-cubic contracts
remain explicit; no three-clean or donor exclusivity contract. -/
theorem C5_from_five_payment_gate (hc : SevenCritical G)
    (h5 : AllC5 G) (hC : (clmzC G).Nonempty)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅)
    (hS : defectSum G ≤ 2)
    (L : Finset V) (g : ℕ) (hCL : Disjoint (clmzC G) L)
    (hL7 : ∀ y ∈ L, G.degree y = 7)
    (hLrecv : ∀ y ∈ L, 1 ≤ neighboursIn G
      (ActualClean G ∪ ActualFiveReceivers G) y)
    (hLcard : L.card = 2*(clmzC G).card + 3*g)
    (hfive : ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ univ.filter (fun v => G.degree v = 5), clmzCharge G v)
    (hother : ∀ v, v ∉ clmzC G → v ∉ ActualClean G →
      G.degree v ≠ 5 → 0 ≤ clmzCharge G v) :
    let k := (clmzC G).card
    let z := (ActualClean G).card
    let p := (ActualFiveReceivers G).card
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 7 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ g = 0) :=
  C5_two_or_three_clean_gate hc h5 hC L g hCL hL7 hLrecv hLcard
    (C5_budget_of_five_payment hc h5 hA hB hS hfive hother)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_from_five_payment_gate
