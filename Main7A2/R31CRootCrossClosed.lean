import Main7A2.R31CForkCertMerged
import Main7A2.R30CRootCrossPhysical
import Main7A2.R28CKiteChargeGateway

open Main7 Finset
namespace Main7A2
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V}

theorem DonorPairs.r30c_rootCross (A : DonorPairs G d I) (hc : SevenCritical G) :
    A.RootCross := A.r30c_rootCross_of_rows hc ForkOrbit.rows_checked

theorem r30c_met_rootCross (hc : SevenCritical G) :
    ∀ d ∈ donorSet G, (metPairs G d).RootCross :=
  fun d _ => (metPairs G d).r30c_rootCross hc

theorem r30c_no_degree_two_of_charge (hc : SevenCritical G)
    (hnonneg : ∀ v, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r28c_no_degree_two_of_charge G hc hnonneg hexcess (r30c_met_rootCross hc)

end Main7A2
#print axioms Main7A2.DonorPairs.r30c_rootCross
#print axioms Main7A2.r30c_met_rootCross
#print axioms Main7A2.r30c_no_degree_two_of_charge
