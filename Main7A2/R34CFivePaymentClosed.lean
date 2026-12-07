import Main7A2.R34CThreeRetainedCapacity
import Main7A2.R33COnlyFiveGateway
import Main7A2.AuditFiveNoFivePayment
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_with_five_capacity (hc : SevenCritical G)
    {x y : V} (exy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (h4 : ∀ v, G.Adj y v → G.degree v ≠ 4) :
    12 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by
  classical
  let F := fullNeighbours G y
  have hF : 3 ≤ F.card := by
    have hv := hc.vizing_adjacency exy.symm
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + A.card at hv
    have hs : A ⊆ F := by
      intro w hw
      obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
    have hh := card_le_card hs
    omega
  change 12 ≤ 3*F.card + 3*(GoodFiveSlots G y).card + (MidFiveSlots G y).card
  by_cases hF4 : 4 ≤ F.card
  · omega
  have hF3 : F.card = 3 := by omega
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hcard : (insert x F).card = 4 := by rw [card_insert_of_notMem hxF,hF3]
  obtain ⟨s,hsN,hsnot⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x F).card < (G.neighborFinset y).card by
      rw [hcard,SimpleGraph.card_neighborFinset_eq_degree,hy]; decide)
  have eys := (G.mem_neighborFinset y s).1 hsN
  have hsx : s ≠ x := fun h => hsnot (by simp [h])
  have hsF : s ∉ F := fun h => hsnot (mem_insert_of_mem h)
  have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨eys,h⟩)
  have hs4 := h4 s eys
  have hsum := critical_adj_degree_sum G hc eys
  have hmax := hc.max_degree_le s
  have hcase : G.degree s = 5 ∨ G.degree s = 6 := by omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour exy
  obtain ⟨γ,hpx,hpy⟩ := five_five_shared_colour hc exy hx hy φ
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have data (w : V) (hw : w ∈ F) :
      G.Adj y w ∧ G.degree w = 7 ∧ x ≠ w ∧ w ≠ s := by
    obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    exact ⟨eyw,hw7,fun h => by rw [h,hw7] at hx; omega,
      fun h => by rw [h] at hw7; omega⟩
  by_cases hl : φ.colour l = γ
  · apply five_five_three_retained_capacity hc exy hx hy hF3 φ γ hpx hpy
    intro w hw
    obtain ⟨eyw,hw7,hxw,hws⟩ := data w hw
    let f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
    exact ⟨f,fun h => φ.proper f l hws (h.trans hl.symm)⟩
  · have hs6 : G.degree s = 6 := by
      rcases hcase with hs5 | hs6
      · exact (hl (five_five_other_low_stem hc exy hx hy (by omega : G.degree s ≤ 5) hsx φ γ hpx hpy l)).elim
      · exact hs6
    let B := F.filter (fun w => ¬ ((lowHits G w).card ≤ 2 ∧ w ∉ clmzC G))
    have hbad (w : V) (hw : w ∈ B) :
        ∃ f : (FanRoot G x y).Adj y w, φ.colour f = γ := by
      obtain ⟨hwF,hn⟩ := mem_filter.mp hw
      obtain ⟨eyw,hw7,hxw,hws⟩ := data w hwF
      have f := (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
      refine ⟨f,?_⟩
      by_contra hf
      have hle := five_five_six_retained_support_good hc exy hx hy hxw eyw.ne hs6 φ γ hpx hpy f hf l hl
      have hnC : w ∉ clmzC G := by
        intro h
        exact five_five_six_retained_no_C hc exy hx hy hs6 h φ γ hpx hpy f hf l hl
      exact hn ⟨hle,hnC⟩
    have hB : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro w hw u hu
      obtain ⟨f,hf⟩ := hbad w hw
      obtain ⟨g,hg⟩ := hbad u hu
      by_contra hn
      exact φ.proper f g hn (hf.trans hg.symm)
    have hpart := card_filter_add_card_filter_not (s := F)
      (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)
    change (GoodFiveSlots G y).card + B.card = F.card at hpart
    omega

theorem five_with_five_payment (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_cases h4 : ∃ u, G.Adj u y ∧ G.degree u = 4
  · obtain ⟨u,eu,hu⟩ := h4
    exact five_payment_tight_45 hc hu hy eu
  · have hn : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
      intro v ev hv
      exact h4 ⟨v,ev.symm,hv⟩
    exact five_payment_of_weighted_capacity_R42 hc hy hn
      (five_with_five_capacity hc e hx hy hn)


/-- All physical five vertices satisfy the original strong payment,
with no global charge or structural premise. -/
theorem all_five_payment (hc : SevenCritical G)
    (y : V) (hy : G.degree y = 5) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤ clmzCharge G y := by
  classical
  by_cases h : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h
    exact five_with_five_payment hc e hx hy
  · exact five_no_five_neighbour_payment hc hy (fun v ev hv => h ⟨v,ev.symm,hv⟩)

end Main7A2.AuditSpecial

namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r34c_fiveSupplementCapacity (hc : SevenCritical G) : FiveSupplementCapacity G := by
  apply fiveSupplementCapacity_of_eighth
  intro v hv
  have h := all_five_payment hc v hv
  have hn : (0 : ℚ) ≤ (PNeighbours G v).card / 2 := by positivity
  linarith

theorem r34c_balanced_nonneg (hc : SevenCritical G) : ∀ v, 0 ≤ balancedCharge G v :=
  r33c_balanced_nonneg_of_five G hc (r34c_fiveSupplementCapacity G hc)

theorem r34c_no_two (hc : SevenCritical G)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2) :
    ∀ x, G.degree x ≠ 2 :=
  r33c_no_two_of_five G hc (r34c_fiveSupplementCapacity G hc) hexcess

end Main7A2
#print axioms Main7A2.AuditSpecial.five_with_five_capacity
#print axioms Main7A2.AuditSpecial.all_five_payment
#print axioms Main7A2.r34c_fiveSupplementCapacity
#print axioms Main7A2.r34c_balanced_nonneg
#print axioms Main7A2.r34c_no_two
