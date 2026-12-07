import Main7A2.AuditR61FiveLocalZeroFiveFive
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem FiveLocalZero.impossible {y : V} (Z : FiveLocalZero G y)
    (hc : SevenCritical G) (hy : G.degree y = 5) : False := by
  classical
  have hn4 := Z.no4
  have hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5 := by
    intro v e hv
    exact localZero_no_five_five hc Z e.symm hv hy
  let F := fullNeighbours G y
  have hF : F.card = 3 ∨ F.card = 4 := by
    have h := Z.four_types hc hy
    have hn := Z.no_two_full hc hy
    change (fullNeighbours G y).card = 3 ∨ (fullNeighbours G y).card = 4
    dsimp only at h
    omega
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
  by_cases hf4 : F.card = 4
  · obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
    have e := (G.mem_neighborFinset y x).1 hxN
    have hns := five_four_full_two_nonsaturated hc e.symm hx hy hf4
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 3)).card by omega)
    obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
    have h := Z.four_full_saturated hc hy hf4 w hwF
    omega
  have hf3 : F.card = 3 := hF.resolve_right hf4
  obtain ⟨s,hsS,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < S.card by simp; omega)
  have hsx : s ≠ x := fun h => hsn (by simp [h])
  obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
  obtain ⟨hsN,hs⟩ := mem_filter.mp hsS
  have eyx := (G.mem_neighborFinset y x).1 hxN
  have eys := (G.mem_neighborFinset y s).1 hsN
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  exact Z.no_two_six hc (show TwoSixPaymentRoot G x y s from ⟨eyx.symm,hx,hy,hs,hsx,l,by change 3 ≤ F.card; omega⟩)



/-- Every genuine five vertex has strictly positive ORIGINAL charge.
No low-excess or special-centre premise. -/
theorem five_charge_strict_positive (hc : SevenCritical G) {y : V}
    (hy : G.degree y = 5) : 0 < clmzCharge G y := by
  have h := five_charge_nonneg hc hy
  by_contra hn
  have hz : clmzCharge G y = 0 := by linarith
  exact (five_local_zero_of_charge hc hy hz).impossible hc hy

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveLocalZero.impossible
#print axioms Main7A2.AuditSpecial.five_charge_strict_positive
