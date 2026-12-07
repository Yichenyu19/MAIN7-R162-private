import Main7A2.AuditR110ClosedBlockCommon
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact specialised private-root capacity target. Two different degree-six
neighbours of x are private relative to y, and x,y share two full neighbours. -/
structure PrivateDoubleSixPair (G : SimpleGraph V) [DecidableRel G.Adj] (x y s t : V) : Prop where
  dx : G.degree x = 5
  dy : G.degree y = 5
  ds : G.degree s = 6
  dt : G.degree t = 6
  xy : x ≠ y
  st : s ≠ t
  exs : G.Adj x s
  ext : G.Adj x t
  nxy : ¬ G.Adj x y
  nys : ¬ G.Adj y s
  nyt : ¬ G.Adj y t
  common : ((fullNeighbours G x).filter (G.Adj y)).card = 2

/-- Select two actual private six-neighbours, rather than abstract stems. -/
theorem collab_private_pair_from_six (hc : SevenCritical G)
    {x y : V} (dx : G.degree x = 5) (dy : G.degree y = 5)
    (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (h6 : 2 ≤ ((G.neighborFinset x).filter (fun a => G.degree a = 6)).card)
    (hn6 : ∀ a, G.degree a = 6 → G.Adj x a → ¬ G.Adj y a)
    (hcommon : ((fullNeighbours G x).filter (G.Adj y)).card = 2) :
    ∃ s t, PrivateDoubleSixPair G x y s t := by
  classical
  let S := (G.neighborFinset x).filter (fun a => G.degree a = 6)
  change 2 ≤ S.card at h6
  obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({s}:Finset V).card < S.card by simp; omega)
  obtain ⟨es,ds⟩ := mem_filter.mp hs
  obtain ⟨et,dt⟩ := mem_filter.mp ht
  have exs := (G.mem_neighborFinset x s).1 es
  have ext := (G.mem_neighborFinset x t).1 et
  exact ⟨s,t,⟨dx,dy,ds,dt,hxy,fun he => htn (by simp [he]),
    exs,ext,hnxy,hn6 s ds exs,hn6 t dt ext,hcommon⟩⟩

theorem collab_two_block_private_entry (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hxy : x ≠ y) (hB : ClosedFiveBlock G {x,y})
    (hμ : clmzCharge G x + clmzCharge G y ≤ 1) :
    ∃ s t, PrivateDoubleSixPair G x y s t := by
  classical
  have hx : x ∈ ({x,y}:Finset V) := by simp
  have hy : y ∈ ({x,y}:Finset V) := by simp
  have dx := (mem_filter.mp (hB.1 hx)).2
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hsum : (∑ a ∈ ({x,y}:Finset V), clmzCharge G a) ≤ 1 := by rw [sum_pair hxy]; exact hμ
  obtain ⟨_,_,_,h6⟩ := r106_two_block_half hc hS hB (card_pair hxy) hsum hx
  exact collab_private_pair_from_six hc dx dy hxy (fun e => hB.2.1 x hx y e dy)
    (by omega) (fun s ds ex ey => r107_two_block_no_shared_six hc hS hxy hB hμ ds ex ey)
    (r110_two_block_exact_common hc hS hxy hB hμ)

theorem collab_three_block_private_entry (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {B : Finset V} (hB : ClosedFiveBlock G B) (h3 : B.card = 3)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∃ x ∈ B, ∃ y ∈ B, ∃ s t, PrivateDoubleSixPair G x y s t := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hcommon⟩ := r110_three_block_exact_pair hc hS hB h3 hμ
  have dx := (mem_filter.mp (hB.1 hx)).2
  have dy := (mem_filter.mp (hB.1 hy)).2
  have hf := (r110_three_block_only_three hc hS hB h3 hμ x hx).1
  have hpart := r68_five_six_full_partition hc dx
    (fun a e h => r44c_no_tight45 G hc hS h dx e.symm) (hB.2.1 x hx)
  obtain ⟨s,t,R⟩ := collab_private_pair_from_six hc dx dy hxy
    (fun e => hB.2.1 x hx y e dy) (by omega)
    (fun s ds ex ey => r108_three_no_shared_six hc hS hB h3 hμ hx hy hxy ds ex ey) hcommon
  exact ⟨x,hx,y,hy,s,t,R⟩

/-- One precisely stated missing theorem suffices to close all nonsingleton
nonempty closed five blocks with budget at most one. -/
theorem collab_block_private_terminal_reduction (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (terminal : ∀ x y s t : V, PrivateDoubleSixPair G x y s t → False)
    {B : Finset V} (hB : ClosedFiveBlock G B) (hpos : B.Nonempty)
    (hμ : (∑ y ∈ B, clmzCharge G y) ≤ 1) :
    ∃ y, B = {y} ∧ clmzCharge G y = 1 := by
  classical
  have hcap := r106_block_card_bound hc hS hB hμ
  have hlo := card_pos.mpr hpos
  have hcases : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4 := by omega
  rcases hcases with h | h | h | h
  · obtain ⟨y,hy⟩ := card_eq_one.mp h
    subst B
    simp only [sum_singleton] at hμ
    exact ⟨y,rfl,(r106_closed_singleton_rigidity hc hS hB hμ).2.2.2⟩
  · obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp h
    subst B
    rw [sum_pair hxy] at hμ
    obtain ⟨s,t,R⟩ := collab_two_block_private_entry hc hS hxy hB hμ
    exact False.elim (terminal x y s t R)
  · obtain ⟨x,_,y,_,s,t,R⟩ := collab_three_block_private_entry hc hS hB h hμ
    exact False.elim (terminal x y s t R)
  · exact False.elim (r106_four_block_impossible hc hS hB h hμ)

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_private_pair_from_six
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_two_block_private_entry
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_three_block_private_entry
#print axioms Main7A2.AuditSpecial.MarkedBudget.collab_block_private_terminal_reduction
