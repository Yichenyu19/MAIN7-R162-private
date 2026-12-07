import Main7A2.AuditR106ClosedBlockProfiles
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r107_three_block_support_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    {y w : V} (hy : y ∈ B) (hw : w ∈ fullNeighbours G y) :
    (lowHits G w).card ≤ 3 := by
  by_contra hn
  have h := card_le_card (r106_closed_low_subset hc hS hB hy hw (by omega))
  omega

theorem r107_three_block_slot_partition (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    {y : V} (hy : y ∈ B) :
    (GoodFiveSlots G y).card + (MidFiveSlots G y).card = (fullNeighbours G y).card := by
  classical
  have hU : GoodFiveSlots G y ∪ MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with hw | hw
      · exact (mem_filter.mp hw).1
      · exact (mem_filter.mp hw).1
    · intro hw
      have h := r107_three_block_support_bound hc hS hB h3 hy hw
      by_cases h2 : (lowHits G w).card ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h2,by simp [r67_C_empty_low_excess hc hS]⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega,by simp [r67_C_empty_low_excess hc hS]⟩)
  have hd : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hw hm
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hm).2.1
    omega
  have h := congrArg Finset.card hU
  rw [card_union_of_disjoint hd] at h
  exact h

theorem r107_three_block_third (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    {y : V} (hy : y ∈ B) : (1/3:ℚ) ≤ clmzCharge G y := by
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hlev := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) dy hn4 (hB.2.1 y hy)
  dsimp only at hlev
  rcases hlev with h | h | h
  · have hp := r107_three_block_slot_partition hc hS hB h3 hy
    have hpQ : ((GoodFiveSlots G y).card:ℚ) + (MidFiveSlots G y).card = 5 := by
      exact_mod_cast (show (GoodFiveSlots G y).card + (MidFiveSlots G y).card = 5 by omega)
    have hid := r43c_ordinary_five_identity hc hS dy hn4
    rw [h.1] at hid
    have hg : (0:ℚ) ≤ (GoodFiveSlots G y).card := by positivity
    have hP : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    linarith
  · exact h.2
  · linarith [h.2]

theorem r107_three_block_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) {y : V} (hy : y ∈ B) :
    clmzCharge G y = 1/3 ∧ PNeighbours G y = ∅ ∧
      (((fullNeighbours G y).card = 5 ∧ (GoodFiveSlots G y).card = 0 ∧ (MidFiveSlots G y).card = 5) ∨
       ((fullNeighbours G y).card = 3 ∧ (GoodFiveSlots G y).card = 2 ∧ (MidFiveSlots G y).card = 1) ∨
       ((fullNeighbours G y).card = 4 ∧ (GoodFiveSlots G y).card = 0 ∧ (MidFiveSlots G y).card = 4)) := by
  classical
  have hthird := r107_three_block_third hc hS hB h3 hy
  have hrest := sum_le_sum (s := B.erase y)
    (fun a ha => r107_three_block_third hc hS hB h3 (mem_erase.mp ha).2)
  simp only [sum_const,nsmul_eq_mul] at hrest
  rw [card_erase_of_mem hy,h3] at hrest
  norm_num at hrest
  have hsum := sum_erase_add B (clmzCharge G) hy
  have he : clmzCharge G y = 1/3 := by linarith
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj y a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dy e.symm
  have hlev := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) dy hn4 (hB.2.1 y hy)
  dsimp only at hlev
  have hparts := r107_three_block_slot_partition hc hS hB h3 hy
  have hpartsQ : ((GoodFiveSlots G y).card:ℚ) + (MidFiveSlots G y).card = (fullNeighbours G y).card := by exact_mod_cast hparts
  have hid := r43c_ordinary_five_identity hc hS dy hn4
  rw [he] at hid
  have hlin : 2*(fullNeighbours G y).card + (GoodFiveSlots G y).card +
      3*(PNeighbours G y).card = 8 := by
    have h : 2*((fullNeighbours G y).card:ℚ) + (GoodFiveSlots G y).card +
        3*(PNeighbours G y).card = 8 := by linarith
    exact_mod_cast h
  rcases hlev with h | h | h
  · have hf := h.1
    rw [hf] at hlin hpartsQ
    have hg : (GoodFiveSlots G y).card = 0 := by omega
    have hp : (PNeighbours G y).card = 0 := by omega
    have hm : (MidFiveSlots G y).card = 5 := by omega
    exact ⟨he,card_eq_zero.mp hp,Or.inl ⟨hf,hg,hm⟩⟩
  · rcases h.1 with hf | hf
    · rw [hf] at hlin
      have hp : (PNeighbours G y).card = 0 := by omega
      exact ⟨he,card_eq_zero.mp hp,Or.inr (Or.inl ⟨hf,by omega,by omega⟩)⟩
    · rw [hf] at hlin
      have hp : (PNeighbours G y).card = 0 := by omega
      exact ⟨he,card_eq_zero.mp hp,Or.inr (Or.inr ⟨hf,by omega,by omega⟩)⟩
  · linarith [h.2]
theorem r107_three_block_mid_equal (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    MidFiveSlots G x = MidFiveSlots G y := by
  classical
  have sub {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
      MidFiveSlots G a ⊆ MidFiveSlots G b := by
    intro w hw
    obtain ⟨hwF,hc',hnC⟩ := mem_filter.mp hw
    have hlow := r106_closed_low_subset hc hS hB ha hwF (by omega)
    have he : lowHits G w = B := eq_of_subset_of_card_le hlow (by rw [h3,hc'])
    have hwb : b ∈ lowHits G w := he.symm ▸ hb
    exact mem_filter.mpr ⟨(mem_fullNeighbours G b w).2
      ⟨((mem_lowHits G w b).1 hwb).1.symm,((mem_fullNeighbours G a w).1 hwF).2⟩,hc',hnC⟩
  exact Subset.antisymm (sub hx hy) (sub hy hx)
theorem r107_three_block_uniform (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    (∀ y ∈ B, (fullNeighbours G y).card = 3 ∧ (MidFiveSlots G y).card = 1) ∨
    (∀ y ∈ B, (fullNeighbours G y).card = 4 ∧ (MidFiveSlots G y).card = 4) ∨
    (∀ y ∈ B, (fullNeighbours G y).card = 5 ∧ (MidFiveSlots G y).card = 5) := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  rcases (r107_three_block_profile hc hS hB h3 hμ hx).2.2 with h5 | h3x | h4
  · right; right
    intro y hy
    have hm := congrArg Finset.card (r107_three_block_mid_equal hc hS hB h3 hx hy)
    rcases (r107_three_block_profile hc hS hB h3 hμ hy).2.2 with h5' | h3' | h4'
    · exact ⟨h5'.1,h5'.2.2⟩
    · omega
    · omega
  · left
    intro y hy
    have hm := congrArg Finset.card (r107_three_block_mid_equal hc hS hB h3 hx hy)
    rcases (r107_three_block_profile hc hS hB h3 hμ hy).2.2 with h5' | h3' | h4'
    · omega
    · exact ⟨h3'.1,h3'.2.2⟩
    · omega
  · right; left
    intro y hy
    have hm := congrArg Finset.card (r107_three_block_mid_equal hc hS hB h3 hx hy)
    rcases (r107_three_block_profile hc hS hB h3 hμ hy).2.2 with h5' | h3' | h4'
    · omega
    · omega
    · exact ⟨h4'.1,h4'.2.2⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_support_bound
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_slot_partition
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_third
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_profile
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_mid_equal
#print axioms Main7A2.AuditSpecial.MarkedBudget.r107_three_block_uniform
