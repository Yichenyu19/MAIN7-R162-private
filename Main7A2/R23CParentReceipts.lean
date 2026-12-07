import Main7A2.R22CDonorSeparation
import Main7A2.CLMZCharge

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The physical parent receipts no longer depend on a separation contract. -/
theorem r23c_parent_receipts (hc : SevenCritical G) :
    ParentReceipts G (clmzCharge G) :=
  clmz_parent_receipts G hc (NearOrbit.r22c_donor_special_separation hc)

/-- Remaining degree-two section obligations, with the entire long-path
donor separation discharged by ordinary kernel proof. -/
theorem r23c_no_degree_two_of_charge (hc : SevenCritical G)
    (hnonneg : ∀ v, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    ∀ x, G.degree x ≠ 2 :=
  no_degree_two_of_clmz G hc (NearOrbit.r22c_donor_special_separation hc)
    hnonneg hexcess cross kite

end Main7A2
#print axioms Main7A2.r23c_parent_receipts
#print axioms Main7A2.r23c_no_degree_two_of_charge
