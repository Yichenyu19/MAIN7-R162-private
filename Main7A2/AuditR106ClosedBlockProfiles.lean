import Main7A2.AuditR106ClosedSingleton
import Main7A2.R56CIndependentHallClosed
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r106_block_card_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) : B.card ≤ 4 := by
  have hq := sum_le_sum (s := B) (fun y hy => r94_five_quarter hc hS (mem_filter.mp (hB.1 hy)).2)
  simp only [sum_const,nsmul_eq_mul] at hq
  have h : (B.card:ℚ) ≤ 4 := by linarith
  exact_mod_cast h

theorem r106_four_block_quarter (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h4 : B.card = 4)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1)
    {y : V} (hy : y ∈ B) : clmzCharge G y = 1/4 := by
  classical
  have hq := r94_five_quarter hc hS (mem_filter.mp (hB.1 hy)).2
  have hrest := sum_le_sum (s := B.erase y)
    (fun a ha => r94_five_quarter hc hS (mem_filter.mp (hB.1 (mem_erase.mp ha).2)).2)
  simp only [sum_const,nsmul_eq_mul] at hrest
  rw [card_erase_of_mem hy,h4] at hrest
  norm_num at hrest
  have hsum := sum_erase_add B (clmzCharge G) hy
  linarith

theorem r106_quarter_support_saturated (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (dy : G.degree y = 5) (hn5 : ∀ a, G.Adj y a → G.degree a ≠ 5)
    (hμ : clmzCharge G y = 1/4) :
    (fullNeighbours G y).card = 5 ∧
      ∀ w ∈ fullNeighbours G y, 4 ≤ (lowHits G w).card := by
  classical
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hlev := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) dy hn4 hn5
  dsimp only at hlev
  have hf : (fullNeighbours G y).card = 5 := by
    rcases hlev with h | h | h
    · exact h.1
    · linarith [h.2]
    · linarith [h.2]
  have hid := r43c_ordinary_five_identity hc hS dy hn4
  rw [hf,hμ] at hid
  have hG : (GoodFiveSlots G y).card = 0 := by
    have hM : (0:ℚ) ≤ (MidFiveSlots G y).card := by positivity
    have hP : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    have hnon : (0:ℚ) ≤ (GoodFiveSlots G y).card := by positivity
    have h : ((GoodFiveSlots G y).card:ℚ) = 0 := by norm_num at hid; linarith
    exact_mod_cast h
  have hM : (MidFiveSlots G y).card = 0 := by
    rw [hG] at hid
    have hP : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    have hnon : (0:ℚ) ≤ (MidFiveSlots G y).card := by positivity
    have h : ((MidFiveSlots G y).card:ℚ) = 0 := by norm_num at hid; linarith
    exact_mod_cast h
  refine ⟨hf,?_⟩
  intro w hw
  by_contra hn
  by_cases h2 : (lowHits G w).card ≤ 2
  · have hm : w ∈ GoodFiveSlots G y := mem_filter.mpr ⟨hw,h2,by simp [r67_C_empty_low_excess hc hS]⟩
    rw [card_eq_zero.mp hG] at hm
    exact notMem_empty w hm
  · have hm : w ∈ MidFiveSlots G y := mem_filter.mpr ⟨hw,by omega,by simp [r67_C_empty_low_excess hc hS]⟩
    rw [card_eq_zero.mp hM] at hm
    exact notMem_empty w hm

theorem r106_four_block_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h4 : B.card = 4)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) : False := by
  classical
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have dy := (mem_filter.mp (hB.1 hy)).2
  obtain ⟨hf,hs⟩ := r106_quarter_support_saturated hc hS dy (hB.2.1 y hy)
    (r106_four_block_quarter hc hS hB h4 hμ hy)
  let Y := fullNeighbours G y
  have hY : Y ⊆ degreeClass G 7 := fun w hw => (mem_degreeClass G w 7).2 ((mem_fullNeighbours G y w).1 hw).2
  have hA : B ⊆ degreeClass G 5 := fun a ha => (mem_degreeClass G a 5).2 (mem_filter.mp (hB.1 ha)).2
  apply r56c_no_K45 hc B hA Y hY h4 hf
  intro a ha w hw
  have hlow := r106_closed_low_subset hc hS hB hy hw (by have := hs w hw; omega)
  have he : lowHits G w = B := eq_of_subset_of_card_le hlow (by rw [h4]; exact hs w hw)
  have hm : a ∈ lowHits G w := he.symm ▸ ha
  exact ((mem_lowHits G w a).1 hm).1.symm

theorem r106_two_block_half (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h2 : B.card = 2)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1)
    {y : V} (hy : y ∈ B) :
    clmzCharge G y = 1/2 ∧ (fullNeighbours G y).card = 3 ∧
      PNeighbours G y = ∅ ∧
      ((G.neighborFinset y).filter (fun a => G.degree a = 6)).card = 2 := by
  classical
  have hhalf := r106_closed_small_half hc hS hB (by omega) hy
  have hrest := sum_le_sum (s := B.erase y)
    (fun a ha => r106_closed_small_half hc hS hB (by omega) (mem_erase.mp ha).2)
  simp only [sum_const,nsmul_eq_mul] at hrest
  rw [card_erase_of_mem hy,h2] at hrest
  norm_num at hrest
  have hsum := sum_erase_add B (clmzCharge G) hy
  have he : clmzCharge G y = 1/2 := by linarith
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hid := r106_closed_small_charge hc hS hB (by omega) hy
  have hFP : (fullNeighbours G y).card + (PNeighbours G y).card = 3 := by
    have h : ((fullNeighbours G y).card:ℚ) + (PNeighbours G y).card = 3 := by linarith
    exact_mod_cast h
  have hf := five_full_count_ge_two_R41 hc dy
  have hf3 : (fullNeighbours G y).card = 3 := by
    by_contra hn
    have hf2 : (fullNeighbours G y).card = 2 := by omega
    have hp := five_two_full_two_receivers hc dy hf2 hn4
    omega
  have hpart := r68_five_six_full_partition hc dy hn4 (hB.2.1 y hy)
  exact ⟨he,hf3,card_eq_zero.mp (by omega),by omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_block_card_bound
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_four_block_quarter
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_quarter_support_saturated
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_four_block_impossible
#print axioms Main7A2.AuditSpecial.MarkedBudget.r106_two_block_half
