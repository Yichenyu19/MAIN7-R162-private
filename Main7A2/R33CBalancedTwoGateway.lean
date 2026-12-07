import Main7A2.R33CBalancedCharge

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

theorem parent_not_C (hc : SevenCritical G) {a : V}
    (ha : a ∈ parentSet G) : a ∉ clmzC G := by
  intro hC
  obtain ⟨x,hx,exa⟩ := (mem_parentSet G a).1 ha
  obtain ⟨_,t,z,_,eat,ht,eaz,hz⟩ := (mem_clmzC G a).1 hC
  have hL := parent_lowHits_singleton G hc hx exa
  have hm : t ∈ lowHits G a := (mem_lowHits G a t).2 ⟨eat,by omega⟩
  rw [hL,mem_singleton] at hm
  rw [hm,hx] at ht
  omega

theorem balancedCharge_parent_eq (hc : SevenCritical G) {a : V}
    (ha : a ∈ parentSet G) : balancedCharge G a = clmzCharge G a := by
  have h7 := parent_degree G hc ha
  exact balancedCharge_ordinary G (by omega) (parent_not_C G hc ha)

theorem balancedCharge_parent_receipts (hc : SevenCritical G) :
    ParentReceipts G (balancedCharge G) := by
  intro a ha
  rw [balancedCharge_parent_eq G hc ha]
  exact r23c_parent_receipts G hc a ha

/-- The complete degree-two exclusion with only quartic nonnegativity
and the weakened five-payment target. There is no C5 nonnegativity
contract, and no external colouring contract. -/
theorem r33c_no_two_of_balanced (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : FiveSupplementCapacity G)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 := by
  apply no_degree_two_of_remaining_contracts hc (balancedCharge G)
    (balancedCharge_parent_receipts G hc) (balancedCharge_nonneg G hc hfour hfive)
    _ (r30c_met_rootCross hc) (r28c_met_rootKite G hc)
  rw [balancedCharge_total G,clmzCharge_total G]
  exact_mod_cast hexcess

theorem r33c_no_two_of_eighth (hc : SevenCritical G)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hfive : ∀ v, G.degree v = 5 →
      (CNeighbours G v).card / (8 : ℚ) ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r33c_no_two_of_balanced G hc hfour (fiveSupplementCapacity_of_eighth G hfive) hexcess

end Main7A2
#print axioms Main7A2.balancedCharge_parent_receipts
#print axioms Main7A2.r33c_no_two_of_balanced
#print axioms Main7A2.r33c_no_two_of_eighth
