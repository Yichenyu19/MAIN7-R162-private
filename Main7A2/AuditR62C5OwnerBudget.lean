import Main7A2.AuditR62C5FiveMargin
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def UnownedFive (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (FiveVertices G).filter (fun v => CNeighbours G v = ∅ ∧ PNeighbours G v = ∅)

def FiveWithCAndFive (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (FiveVertices G).filter (fun v => (CNeighbours G v).Nonempty ∧
    ∃ x, G.Adj x v ∧ G.degree x = 5)

/-- A mixed incidence/charge inequality, on actual vertex sets.
Every five-five endpoint owning C costs three twelfths, and
every five vertex without either kind of owner incidence costs one. -/
theorem r62_two_clean_weighted_owner_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2) :
    3*(FiveWithCAndFive G).card + (UnownedFive G).card +
      6*(ActualFiveReceivers G).card ≤ 3*(clmzC G).card := by
  classical
  let A := FiveWithCAndFive G
  let U := UnownedFive G
  have hd : Disjoint A U := by
    apply disjoint_left.mpr
    intro v hv hu
    have h := (mem_filter.mp hv).2.1
    rw [(mem_filter.mp hu).2.1] at h
    simp at h
  have hA : (∑ v ∈ A, (1/4:ℚ)) ≤ ∑ v ∈ A, WeightedFiveSlack G v := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hv5,hC,x,e,hx⟩ := mem_filter.mp hv
    obtain ⟨a,ha⟩ := hC
    obtain ⟨haC,eva⟩ := mem_filter.mp ha
    exact r62_two_clean_five_C_margin hc (all_C5_low_excess hc hS) hz e hx
      (mem_filter.mp hv5).2 eva haC
  have hU : (∑ v ∈ U, (1/12:ℚ)) ≤ ∑ v ∈ U, WeightedFiveSlack G v := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hv5,hC,hP⟩ := mem_filter.mp hv
    exact r62_unowned_five_slack hc (mem_filter.mp hv5).2 hC hP
  have hsub : A ∪ U ⊆ FiveVertices G := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsum := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
    (fun v hv _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv)
  rw [sum_union hd] at hsum
  simp only [sum_const,nsmul_eq_mul] at hA hU
  have hbudget := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hz] at hbudget
  have hq : (3:ℚ)*A.card + U.card + 6*(ActualFiveReceivers G).card ≤ 3*(clmzC G).card := by
    linarith
  exact_mod_cast hq

theorem r62_two_clean_equal_owner_cover (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card) :
    FiveWithCAndFive G = ∅ ∧ UnownedFive G = ∅ := by
  have h := r62_two_clean_weighted_owner_budget hc hS hz
  exact ⟨card_eq_zero.mp (by omega),card_eq_zero.mp (by omega)⟩

theorem r62_two_clean_tight45_requires_gap (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    {x y : V} (hx : G.degree x = 4) (hy : G.degree y = 5) (e : G.Adj x y) :
    2*(ActualFiveReceivers G).card + 2 ≤ (clmzC G).card := by
  classical
  have h := five_payment_tight_45_margin_R43 hc hx hy e
  have hlocal : (1/2:ℚ) ≤ WeightedFiveSlack G y := by
    unfold WeightedFiveSlack
    linarith
  have hm : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
  have hle := single_le_sum (f := WeightedFiveSlack G)
    (fun v hv => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv) hm
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hz] at hb
  have hq : (2:ℚ)*(ActualFiveReceivers G).card + 2 ≤ (clmzC G).card := by linarith
  exact_mod_cast hq

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62_two_clean_weighted_owner_budget
#print axioms Main7A2.AuditSpecial.r62_two_clean_equal_owner_cover
#print axioms Main7A2.AuditSpecial.r62_two_clean_tight45_requires_gap
