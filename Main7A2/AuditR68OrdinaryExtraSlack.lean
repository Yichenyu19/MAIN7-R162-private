import Main7A2.AuditR68OrdinaryFiveMargin
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r68_independent_five_slack_levels (hc : SevenCritical G)
    (hC : clmzC G = ∅)
    {y : V} (hy : G.degree y = 5)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    let f := (fullNeighbours G y).card
    (f = 5 ∧ (1/4:ℚ) ≤ WeightedFiveSlack G y) ∨
    ((f = 3 ∨ f = 4) ∧ (1/3:ℚ) ≤ WeightedFiveSlack G y) ∨
    (f = 2 ∧ 1 ≤ clmzCharge G y) := by
  classical
  dsimp only
  let F := fullNeighbours G y
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  let g := (GoodFiveSlots G y).card
  let m := (MidFiveSlots G y).card
  let p := (PNeighbours G y).card
  have hF := five_full_count_ge_two_R41 hc hy
  have hFu := r65_full_card_le_five hy
  have hpart := r68_five_six_full_partition hc hy hn4 hn5
  change 2 ≤ F.card at hF
  change F.card ≤ 5 at hFu
  change F.card + S.card = 5 at hpart
  have hI := five_weighted_capacity_identity_R42 hc hy hn4
  rw [r68_C_neighbours_empty hC y,card_empty] at hI
  change clmzCharge G y - (0:ℕ)/(8:ℚ) - p/(2:ℚ) =
    -1 + F.card/(4:ℚ) + g/(4:ℚ) + m/(12:ℚ) at hI
  have hslack : WeightedFiveSlack G y = clmzCharge G y - p/(2:ℚ) := by
    unfold WeightedFiveSlack
    rw [r68_C_neighbours_empty hC y,card_empty]
    change clmzCharge G y - (0:ℕ)/(8:ℚ) - p/(2:ℚ) = _
    norm_num
  by_cases h5 : F.card = 5
  · left
    refine ⟨h5,?_⟩
    rw [h5] at hI
    have hp : (0:ℚ) ≤ p := by positivity
    have hg : (0:ℚ) ≤ g := by positivity
    have hm : (0:ℚ) ≤ m := by positivity
    linarith
  have hparts := r65_nonsaturated_card hc hy (by change F.card < 5; omega)
  rw [r68_C_neighbours_empty hC y,card_empty] at hparts
  change 0 + g + m = F.card at hparts
  by_cases h2 : F.card = 2
  · right; right
    refine ⟨h2,?_⟩
    have hP := five_two_full_two_receivers hc hy h2 hn4
    have hq := five_payment_all hc hy
    rw [r68_C_neighbours_empty hC y,card_empty] at hq
    have hpq : (2:ℚ) ≤ (PNeighbours G y).card := by exact_mod_cast hP
    linarith
  right; left
  have hf34 : F.card = 3 ∨ F.card = 4 := by omega
  refine ⟨hf34,?_⟩
  have hpq : (0:ℚ) ≤ p := by positivity
  have hgq : (0:ℚ) ≤ g := by positivity
  have hgm : (g:ℚ) + m = F.card := by exact_mod_cast (show g+m=F.card by omega)
  rcases hf34 with h3 | h4
  · obtain ⟨x,hxS⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨s,hsS,hsn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x} : Finset V).card < S.card by simp; omega)
    have hsx : s ≠ x := fun h => hsn (by simp [h])
    obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
    obtain ⟨hsN,hs⟩ := mem_filter.mp hsS
    have eyx := (G.mem_neighborFinset y x).1 hxN
    have eys := (G.mem_neighborFinset y s).1 hsN
    have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
    have hsmall := five_two_six_two_small hc
      (show TwoSixPaymentRoot G x y s from ⟨eyx.symm,hx,hy,hs,hsx,l,by change 3 ≤ F.card; omega⟩)
    have he : SmallFiveSupports G y = GoodFiveSlots G y := by
      ext w
      simp [SmallFiveSupports,GoodFiveSlots,hC]
    rw [he] at hsmall
    change 2 ≤ g at hsmall
    have hg : (2:ℚ) ≤ g := by exact_mod_cast hsmall
    rw [h3] at hgm hI
    norm_num at hgm hI
    linarith
  · rw [h4] at hgm hI
    norm_num at hgm hI
    linarith


/-- Except for the two-full, two-private-receiver type, every
ordinary five owner has an additional margin AFTER paying P. -/
theorem r68_non_two_full_five_slack (hc : SevenCritical G)
    (hC : clmzC G = ∅) {y : V} (hy : G.degree y = 5)
    (hf : (fullNeighbours G y).card ≠ 2) :
    (1/6:ℚ) ≤ WeightedFiveSlack G y := by
  by_cases h4 : ∃ x, G.Adj x y ∧ G.degree x = 4
  · obtain ⟨x,e,hx⟩ := h4
    have h := five_payment_tight_45_margin_R43 hc hx hy e
    unfold WeightedFiveSlack
    linarith
  by_cases h5 : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h5
    exact r64_five_five_no_C_margin hc e hx hy (r68_C_neighbours_empty hC y)
  have h := r68_independent_five_slack_levels hc hC hy
    (fun v e hv => h4 ⟨v,e.symm,hv⟩) (fun v e hv => h5 ⟨v,e.symm,hv⟩)
  dsimp only at h
  rcases h with h | h | h
  · linarith [h.2]
  · linarith [h.2]
  · exact False.elim (hf h.1)

theorem r68_non_two_full_independent_slack (hc : SevenCritical G)
    (hC : clmzC G = ∅) {y : V} (hy : G.degree y = 5)
    (hf : (fullNeighbours G y).card ≠ 2)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (1/4:ℚ) ≤ WeightedFiveSlack G y := by
  by_cases h4 : ∃ x, G.Adj x y ∧ G.degree x = 4
  · obtain ⟨x,e,hx⟩ := h4
    have h := five_payment_tight_45_margin_R43 hc hx hy e
    unfold WeightedFiveSlack
    linarith
  have h := r68_independent_five_slack_levels hc hC hy
    (fun v e hv => h4 ⟨v,e.symm,hv⟩) hn5
  dsimp only at h
  rcases h with h | h | h
  · exact h.2
  · linarith [h.2]
  · exact False.elim (hf h.1)

def OrdinaryFiveExtra (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (FiveVertices G).filter (fun y => (fullNeighbours G y).card ≠ 2)

theorem r68_joint_receiver_slack_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    6*(ActualClean G).card + 3*(ActualFiveReceivers G).card +
      (OrdinaryFiveExtra G).card ≤ 12 := by
  classical
  have hC := r67_C_empty_low_excess hc hS
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hC,card_empty] at hb
  have hsub : OrdinaryFiveExtra G ⊆ FiveVertices G := filter_subset _ _
  have hsum := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
    (fun v hv _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv)
  have hmargin : (∑ v ∈ OrdinaryFiveExtra G, (1/6:ℚ)) ≤
      ∑ v ∈ OrdinaryFiveExtra G, WeightedFiveSlack G v := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hvF,hf⟩ := mem_filter.mp hv
    exact r68_non_two_full_five_slack hc hC (mem_filter.mp hvF).2 hf
  simp only [sum_const,nsmul_eq_mul] at hmargin
  have hq : 6*((ActualClean G).card:ℚ) + 3*(ActualFiveReceivers G).card +
      (OrdinaryFiveExtra G).card ≤ 12 := by norm_num at hb; linarith
  exact_mod_cast hq

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r68_independent_five_slack_levels
#print axioms Main7A2.AuditSpecial.r68_non_two_full_five_slack
#print axioms Main7A2.AuditSpecial.r68_non_two_full_independent_slack
#print axioms Main7A2.AuditSpecial.r68_joint_receiver_slack_budget
