import Main7A2.AuditR110ThreeHigh
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r110_block_common_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y)
    (hf : (fullNeighbours G x).card ≤ 4) :
    ((fullNeighbours G x).filter (G.Adj y)).card ≤ 2 := by
  classical
  have dx := (mem_filter.mp (hB.1 hx)).2
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hn4 : ∀ a, G.Adj x a → G.degree a ≠ 4 := fun a e h => r44c_no_tight45 G hc hS h dx e.symm
  have hpart := r68_five_six_full_partition hc dx hn4 (hB.2.1 x hx)
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < ((G.neighborFinset x).filter (fun a => G.degree a = 6)).card by omega)
  obtain ⟨he,ds⟩ := mem_filter.mp hs
  have hys : y ≠ s := by intro h; rw [h,ds] at dy; omega
  exact ProtectedRouting.three_high_common_bound hc hS ((G.mem_neighborFinset x s).1 he)
    dx ds hxy.symm hys (fun h => hB.2.1 x hx y h dy) (by omega)

theorem r110_two_block_exact_common (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hxy : x ≠ y) (hB : ClosedFiveBlock G {x,y})
    (hμ : clmzCharge G x + clmzCharge G y ≤ 1) :
    ((fullNeighbours G x).filter (G.Adj y)).card = 2 := by
  classical
  have hsum : (∑ a ∈ ({x,y}:Finset V), clmzCharge G a) ≤ 1 := by rw [sum_pair hxy]; exact hμ
  obtain ⟨_,hf,_,_⟩ := r106_two_block_half hc hS hB (card_pair hxy) hsum (show x ∈ ({x,y}:Finset V) by simp)
  have hlo := r107_two_block_common_ge_two hc hS hxy hB hμ
  have hhi := r110_block_common_bound hc hS hB (show x ∈ ({x,y}:Finset V) by simp)
    (show y ∈ ({x,y}:Finset V) by simp) hxy (by omega)
  omega

theorem r110_three_block_only_three (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∀ y ∈ B, (fullNeighbours G y).card = 3 ∧ (MidFiveSlots G y).card = 1 := by
  classical
  rcases r108_three_uniform_exact hc hS hB h3 hμ with h | h
  · exact h
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x}:Finset V).card < B.card by simp; omega)
    have hxy : x ≠ y := fun he => hyn (by simp [← he])
    obtain ⟨hf,hm⟩ := h x hx
    have hlo := card_le_card (r108_three_mid_common hc hS hB h3 hx hy)
    have hhi := r110_block_common_bound hc hS hB hx hy hxy (by omega)
    omega

theorem r110_three_block_exact_pair (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ ((fullNeighbours G x).filter (G.Adj y)).card = 2 := by
  obtain ⟨x,hx,y,hy,hxy,hlo⟩ := r108_three_common_pair_exists hc hS hB h3 hμ
  have hf := (r110_three_block_only_three hc hS hB h3 hμ x hx).1
  have hhi := r110_block_common_bound hc hS hB hx hy hxy (by omega)
  exact ⟨x,hx,y,hy,hxy,by omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r110_block_common_bound
#print axioms Main7A2.AuditSpecial.MarkedBudget.r110_two_block_exact_common
#print axioms Main7A2.AuditSpecial.MarkedBudget.r110_three_block_only_three
#print axioms Main7A2.AuditSpecial.MarkedBudget.r110_three_block_exact_pair
