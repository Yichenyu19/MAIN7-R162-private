import Main7A2.R28CRootKiteClosed
import Main7A2.R23CParentReceipts

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The entire kite contract is discharged, for every actual donor. -/
theorem r28c_met_rootKite (hc : SevenCritical G) :
    ∀ d ∈ donorSet G, (metPairs G d).RootKite :=
  fun d _ => (metPairs G d).r28c_rootKite hc

/-- Only the cross rule and the global nonnegativity/low excess assumptions
remain in the degree-two closure; no kite contract remains. -/
theorem r28c_no_degree_two_of_charge (hc : SevenCritical G)
    (hnonneg : ∀ v, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross) :
    ∀ x, G.degree x ≠ 2 :=
  r23c_no_degree_two_of_charge G hc hnonneg hexcess cross (r28c_met_rootKite G hc)

end Main7A2
#print axioms Main7A2.r28c_met_rootKite
#print axioms Main7A2.r28c_no_degree_two_of_charge
