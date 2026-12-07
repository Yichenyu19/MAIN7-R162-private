import Main7A2.AuditFiveWeightedGateway
import Main7A2.AuditC5Multiplicity

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def WeightedFiveSlack (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ :=
  clmzCharge G v - (CNeighbours G v).card / (8:ℚ) -
    (PNeighbours G v).card / (2:ℚ)

theorem weighted_five_slack_nonneg (hc : SevenCritical G)
    (hgood : FiveWeightedCapacity G) {v : V} (hv : v ∈ FiveVertices G) :
    0 ≤ WeightedFiveSlack G v := by
  classical
  have hx := (mem_filter.mp hv).2
  have h := local_five_payment_weighted hc hgood hx
  unfold WeightedFiveSlack
  linarith

theorem weighted_five_slack_sum (hc : SevenCritical G) (h5 : AllC5 G) :
    (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) =
      (∑ v ∈ FiveVertices G, clmzCharge G v) -
      ((clmzC G).card : ℚ)/8 - ((ActualFiveReceivers G).card : ℚ)/2 := by
  classical
  have hC := five_owner_incidence_sum (G := G) (clmzC G)
    (fun w hw => C5_unique_five_owner hc h5 hw)
  have hP := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  unfold WeightedFiveSlack
  simp_rw [sum_sub_distrib,div_eq_mul_inv]
  rw [← sum_mul,← sum_mul]
  change (∑ v ∈ FiveVertices G, clmzCharge G v) -
    (∑ x ∈ FiveVertices G, (((clmzC G).filter (G.Adj x)).card : ℚ)) * (8:ℚ)⁻¹ -
    (∑ x ∈ FiveVertices G, (((ActualFiveReceivers G).filter (G.Adj x)).card : ℚ)) * (2:ℚ)⁻¹ = _
  rw [hC,hP]

/-- Exact remaining budget of all five-vertex payment surpluses. -/
theorem C5_weighted_slack_budget (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v) :
    (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤
      2 - ((ActualClean G).card : ℚ) +
      ((clmzC G).card : ℚ)/4 - ((ActualFiveReceivers G).card : ℚ)/2 := by
  have hother := C5_other_nonneg_of_four_R41 hc hA hB hfour
  classical
  let C := clmzC G
  let Z := ActualClean G
  let F := (univ : Finset V).filter (fun v => G.degree v = 5)
  have hCZ : Disjoint C Z := by
    apply disjoint_left.mpr
    intro v hv hz
    obtain ⟨x,s,hx,hs,e,f⟩ := h5 v hv
    have hm : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G v).Nonempty from ⟨x,hm⟩)
    have h0 := (mem_filter.mp hz).2.2
    omega
  have hUF : Disjoint (C ∪ Z) F := by
    apply disjoint_left.mpr
    intro v hv hf
    have hdeg := (mem_filter.mp hf).2
    rcases mem_union.mp hv with hv | hv
    · have h7 := ((mem_clmzC G v).1 hv).1
      omega
    · have h7 := (mem_filter.mp hv).2.1
      omega
  have hsum : (∑ v ∈ C, clmzCharge G v) + (∑ v ∈ Z, clmzCharge G v) +
      ∑ v ∈ F, clmzCharge G v ≤ ∑ v, clmzCharge G v := by
    rw [← sum_union hCZ,← sum_union hUF]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro v _ hn
    have hC : v ∉ C := fun h => hn (mem_union_left F (mem_union_left Z h))
    have hZ : v ∉ Z := fun h => hn (mem_union_left F (mem_union_right C h))
    have hF : G.degree v ≠ 5 := fun h => hn (mem_union_right (C ∪ Z) (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact hother v hC hZ hF
  have htotal := pure_charge_total_le_two hS
  have hCZq := C5_clean_joint_charge hc h5 hA hB

  have hslack := weighted_five_slack_sum hc h5
  change (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) =
      (∑ v ∈ F, clmzCharge G v) - (C.card : ℚ)/8 - ((ActualFiveReceivers G).card : ℚ)/2 at hslack
  change (Z.card : ℚ) - 3/8 * (C.card : ℚ) ≤
    (∑ y ∈ C, clmzCharge G y) + ∑ w ∈ Z, clmzCharge G w at hCZq
  change (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤
    2 - (Z.card : ℚ) + (C.card : ℚ)/4 - ((ActualFiveReceivers G).card : ℚ)/2
  linarith

/-- The original A2 equality parameters force ZERO local slack
at every real five-vertex; no cancellation of negative slack is used. -/
theorem C5_equality_weighted_slack_zero (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hgood : FiveWeightedCapacity G)
    (hz : (ActualClean G).card = 3) (hk : (clmzC G).card = 4)
    (hp : (ActualFiveReceivers G).card = 0)
    {v : V} (hv : G.degree v = 5) : WeightedFiveSlack G v = 0 := by
  classical
  have hsum := C5_weighted_slack_budget hc h5 hA hB hS hfour
  rw [hz,hk,hp] at hsum
  norm_num at hsum
  have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
  have hn (w : V) (hw : w ∈ FiveVertices G) := weighted_five_slack_nonneg hc hgood hw
  have hle := single_le_sum (f := WeightedFiveSlack G) (fun w hw => hn w hw) hm
  linarith [hn v hm]

/-- In the global equality region, no 4--5 edge is possible
and the exact weighted capacity has one of four possible signatures. -/
theorem C5_equality_weighted_structure (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hfour : ∀ v, G.degree v = 4 → 0 ≤ clmzCharge G v)
    (hgood : FiveWeightedCapacity G)
    (hz : (ActualClean G).card = 3) (hk : (clmzC G).card = 4)
    (hp : (ActualFiveReceivers G).card = 0)
    {v : V} (hv : G.degree v = 5) :
    (∀ w, G.Adj v w → G.degree w ≠ 4) ∧
    3*(fullNeighbours G v).card + 3*(GoodFiveSlots G v).card +
      (MidFiveSlots G v).card = 12 := by
  classical
  have hzero := C5_equality_weighted_slack_zero hc h5 hA hB hS hfour hgood hz hk hp hv
  have h4 : ∀ w, G.Adj v w → G.degree w ≠ 4 := by
    intro w e hw
    have h := five_payment_tight_45_margin_R43 hc hw hv e.symm
    unfold WeightedFiveSlack at hzero
    linarith
  refine ⟨h4,?_⟩
  have he := five_weighted_capacity_identity_R42 hc hv h4
  unfold WeightedFiveSlack at hzero
  have hq : 3*((fullNeighbours G v).card:ℚ) +
      3*((GoodFiveSlots G v).card:ℚ) + ((MidFiveSlots G v).card:ℚ) = 12 := by linarith
  exact_mod_cast hq

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.weighted_five_slack_nonneg
#print axioms Main7A2.AuditSpecial.weighted_five_slack_sum
#print axioms Main7A2.AuditSpecial.C5_weighted_slack_budget
#print axioms Main7A2.AuditSpecial.C5_equality_weighted_slack_zero
#print axioms Main7A2.AuditSpecial.C5_equality_weighted_structure
