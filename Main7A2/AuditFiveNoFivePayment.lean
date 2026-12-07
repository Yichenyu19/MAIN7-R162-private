import Main7A2.AuditFiveSixTwoSixPaymentClosed
import Main7A2.AuditFiveFivePaymentClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All physical five vertices without another five neighbour
satisfy the adjusted payment inequality, without any assumption
on a colour table, clean receivers, or global charge. -/
theorem five_no_five_neighbour_payment (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_cases h4 : ∃ u, G.Adj u y ∧ G.degree u = 4
  · obtain ⟨u,eu,hu⟩ := h4
    exact five_payment_tight_45 hc hu hy eu
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v e h
    exact h4 ⟨v,e.symm,h⟩
  let F := fullNeighbours G y
  have hF : 2 ≤ F.card := five_full_count_ge_two_R41 hc hy
  by_cases hf4 : 4 ≤ F.card
  · exact five_payment_of_weighted_capacity_R42 hc hy hn4 (by change 4 ≤ (fullNeighbours G y).card at hf4; omega)
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  have he : F ∪ S = G.neighborFinset y := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 h).1
      · exact (mem_filter.mp h).1
    · intro h
      have ev := (G.mem_neighborFinset y v).1 h
      have hsum := critical_adj_degree_sum G hc ev
      have hmax := hc.max_degree_le v
      have hne4 := hn4 v ev
      have hne5 := hn5 v ev
      have hd : G.degree v = 6 ∨ G.degree v = 7 := by omega
      rcases hd with hd | hd
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hd⟩)
      · exact mem_union_left _ ((mem_fullNeighbours G y v).2 ⟨ev,hd⟩)
  have hd : Disjoint F S := by
    apply disjoint_left.mpr
    intro v hv hs
    have h7 := ((mem_fullNeighbours G y v).1 hv).2
    have h6 := (mem_filter.mp hs).2
    omega
  have hcFS := congrArg Finset.card he
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hy] at hcFS
  obtain ⟨x,hxS⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨s,hsS,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < S.card by simp; omega)
  have hsx : s ≠ x := fun h => hsn (by simp [h])
  obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
  obtain ⟨hsN,hs⟩ := mem_filter.mp hsS
  have eyx := (G.mem_neighborFinset y x).1 hxN
  have eys := (G.mem_neighborFinset y s).1 hsN
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  by_cases hf3 : 3 ≤ F.card
  · exact five_two_six_payment hc (show TwoSixPaymentRoot G x y s from ⟨eyx.symm,hx,hy,hs,hsx,l,hf3⟩)
  obtain ⟨t,htS,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,s} : Finset V).card < S.card by rw [card_pair hsx.symm]; omega)
  have htx : t ≠ x := fun h => htn (by simp [h])
  have hts : t ≠ s := fun h => htn (by simp [h])
  obtain ⟨htN,ht⟩ := mem_filter.mp htS
  have eyt := (G.mem_neighborFinset y t).1 htN
  have j := (fanRoot_adj_of_ne eyt.symm htx eyt.ne.symm).symm
  exact five_three_six_payment hc (show TwoSixRoot G x y s t from
    ⟨eyx.symm,hx,hy,hs,ht,hsx,htx,hts.symm,l,j⟩)

/-- Complete pointwise payment in the two-clean C5 region. -/
theorem two_clean_all_five_payment (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) :
    ∀ y, G.degree y = 5 →
      (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤ clmzCharge G y := by
  classical
  intro y hy
  by_cases h : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h
    exact two_clean_five_with_five_payment hc h5 hz e hx hy
  · exact five_no_five_neighbour_payment hc hy (fun v ev hv => h ⟨v,ev.symm,hv⟩)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_no_five_neighbour_payment
#print axioms Main7A2.AuditSpecial.two_clean_all_five_payment
