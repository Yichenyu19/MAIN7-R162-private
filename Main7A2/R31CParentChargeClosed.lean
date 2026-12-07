import Main7A2.R31CRootCrossClosed
import Main7A2.CLMZOrdinaryCharge

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- All physical two-vertex parent capacities, with neither colouring
contract retained as a hypothesis. -/
theorem r31c_parent_capacity (hc : SevenCritical G) (d : V) :
    (allParentHits G d).card ≤ 5 ∧
      ((allParentHits G d).card = 5 →
        (metTerminals G d).card = 3 ∧ (metPairs G d).doubleSet.card = 2) :=
  all_parent_hits_le_five G hc ((metPairs G d).r30c_rootCross hc)
    ((metPairs G d).r28c_rootKite hc)

/-- Unconditional nonnegativity of every actual two-vertex parent. -/
theorem r31c_parent_nonneg (hc : SevenCritical G) {a : V}
    (ha : a ∈ parentSet G) : 0 ≤ clmzCharge G a :=
  clmzCharge_parent_nonneg G hc (NearOrbit.r22c_donor_special_separation hc)
    (r30c_met_rootCross hc) (r28c_met_rootKite G hc) ha

/-- A single remaining charge interface: nonnegativity is only required
on four- and five-vertices and on the two special sets B and C. -/
theorem r31c_nonneg_of_residual (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : ∀ v, G.degree v = 5 → 0 ≤ clmzCharge G v)
    (hB : ∀ v ∈ clmzB G, 0 ≤ clmzCharge G v)
    (hC : ∀ v ∈ clmzC G, 0 ≤ clmzCharge G v) :
    ∀ v, 0 ≤ clmzCharge G v := by
  intro v
  have hlo := critical_min_degree_two G hc v
  have hhi := hc.max_degree_le v
  have hcases : G.degree v = 2 ∨ G.degree v = 3 ∨ G.degree v = 4 ∨
      G.degree v = 5 ∨ G.degree v = 6 ∨ G.degree v = 7 := by omega
  rcases hcases with h | h | h | h | h | h
  · rw [clmzCharge_two_zero G hc h]
  · rw [clmzCharge_three_zero G hc h]
  · exact hfour v h
  · exact hfive v h
  · by_cases hb : v ∈ clmzB G
    · exact hB v hb
    · exact clmzCharge_six_not_B_nonneg G h hb
  · by_cases ha : v ∈ parentSet G
    · exact r31c_parent_nonneg G hc ha
    · by_cases hc' : v ∈ clmzC G
      · exact hC v hc'
      · exact ordinary_full_nonneg G hc h ha hc'

theorem r31c_no_two_of_residual (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : ∀ v, G.degree v = 5 → 0 ≤ clmzCharge G v)
    (hB : ∀ v ∈ clmzB G, 0 ≤ clmzCharge G v)
    (hC : ∀ v ∈ clmzC G, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r30c_no_degree_two_of_charge hc (r31c_nonneg_of_residual G hc hfour hfive hB hC)
    hexcess

end Main7A2
#print axioms Main7A2.r31c_parent_capacity
#print axioms Main7A2.r31c_parent_nonneg
#print axioms Main7A2.r31c_nonneg_of_residual
#print axioms Main7A2.r31c_no_two_of_residual
