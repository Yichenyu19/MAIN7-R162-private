import Main7A2.R43COrdinaryGateway
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the ordinary region the weighted identity is an actual
charge identity with a private-receiver correction. -/
theorem r43c_ordinary_five_identity (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y : V} (hy : G.degree y = 5)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4) :
    clmzCharge G y = -1 + (fullNeighbours G y).card/(4:ℚ) +
      (GoodFiveSlots G y).card/(4:ℚ) + (MidFiveSlots G y).card/(12:ℚ) +
      (PNeighbours G y).card/(2:ℚ) := by
  have hC := r67_C_empty_low_excess hc hS
  have he : CNeighbours G y = ∅ := by simp [CNeighbours,hC]
  have h := five_weighted_capacity_identity_R42 hc hy hn4
  rw [he,card_empty] at h
  norm_num at h
  linarith

/-- A five-owner with no adjacent five has a quarter-unit margin.
This is independent of the unresolved ordinary global structure. -/
theorem r43c_ordinary_five_quarter (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y : V} (hy : G.degree y = 5)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (1/4:ℚ) ≤ clmzCharge G y := by
  classical
  by_cases h4 : ∃ v, G.Adj y v ∧ G.degree v = 4
  · obtain ⟨v,ev,hv⟩ := h4
    have h := tight_45_five_ge_one G hc hv hy ev.symm
    linarith
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := fun v ev hv => h4 ⟨v,ev,hv⟩
  let F := fullNeighbours G y
  let A := GoodFiveSlots G y
  let B := MidFiveSlots G y
  let P := PNeighbours G y
  have hmin := five_full_count_ge_two_R41 hc hy
  have hmax := r65_full_card_le_five hy
  change 2 ≤ F.card at hmin
  change F.card ≤ 5 at hmax
  have hC := r67_C_empty_low_excess hc hS
  have he : CNeighbours G y = ∅ := by simp [CNeighbours,hC]
  have hid := r43c_ordinary_five_identity hc hS hy hn4
  change clmzCharge G y = -1 + (F.card:ℚ)/4 + (A.card:ℚ)/4 +
    (B.card:ℚ)/12 + (P.card:ℚ)/2 at hid
  have hcap : 15 ≤ 3*F.card + 3*A.card + B.card + 6*P.card := by
    by_cases hf5 : F.card = 5
    · omega
    have hpart := r65_nonsaturated_card hc hy (by change F.card < 5; omega)
    rw [he,card_empty] at hpart
    change 0 + A.card + B.card = F.card at hpart
    by_cases hf2 : F.card = 2
    · have hP := five_two_full_two_receivers hc hy hf2 hn4
      change 2 ≤ P.card at hP
      omega
    by_cases hf4 : F.card = 4
    · omega
    have hf3 : F.card = 3 := by omega
    let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
    have hFS : F ∪ S = G.neighborFinset y := by
      ext v
      constructor
      · intro h
        rcases mem_union.mp h with h | h
        · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 h).1
        · exact (mem_filter.mp h).1
      · intro h
        have e := (G.mem_neighborFinset y v).1 h
        have hs := critical_adj_degree_sum G hc e
        have hm := hc.max_degree_le v
        have h4 := hn4 v e
        have h5 := hn5 v e
        have hd : G.degree v = 6 ∨ G.degree v = 7 := by omega
        rcases hd with hd | hd
        · exact mem_union_right _ (mem_filter.mpr ⟨h,hd⟩)
        · exact mem_union_left _ ((mem_fullNeighbours G y v).2 ⟨e,hd⟩)
    have hdis : Disjoint F S := by
      apply disjoint_left.mpr
      intro v hv hs
      have h7 := ((mem_fullNeighbours G y v).1 hv).2
      have h6 := (mem_filter.mp hs).2
      omega
    have hcard := congrArg Finset.card hFS
    rw [card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree,hy] at hcard
    have hS2 : S.card = 2 := by omega
    obtain ⟨x,s,hxs,hpair⟩ := card_eq_two.mp hS2
    have hxS : x ∈ S := by rw [hpair]; simp
    have hsS : s ∈ S := by rw [hpair]; simp
    obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
    obtain ⟨hsN,hs⟩ := mem_filter.mp hsS
    have eyx := (G.mem_neighborFinset y x).1 hxN
    have eys := (G.mem_neighborFinset y s).1 hsN
    have l := (fanRoot_adj_of_ne eys.symm hxs.symm eys.ne.symm).symm
    have hsmall := five_two_six_two_small hc
      (show TwoSixPaymentRoot G x y s from ⟨eyx.symm,hx,hy,hs,hxs.symm,l,by change 3 ≤ F.card; omega⟩)
    have hsub : SmallFiveSupports G y ⊆ A := by
      intro w hw
      obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwF,hwL,by simp [hC]⟩
    have hh := card_le_card hsub
    omega
  have hq : (15:ℚ) ≤ 3*(F.card:ℚ) + 3*(A.card:ℚ) + B.card + 6*P.card := by exact_mod_cast hcap
  linarith

/-- A uniform one-sixth margin even when adjacent fives are
allowed; the ordinary fifth population is therefore finite. -/
theorem r43c_ordinary_five_sixth (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y : V} (hy : G.degree y = 5) :
    (1/6:ℚ) ≤ clmzCharge G y := by
  classical
  by_cases h : ∃ v, G.Adj y v ∧ G.degree v = 5
  · obtain ⟨x,e,hx⟩ := h
    have hC := r67_C_empty_low_excess hc hS
    have he : CNeighbours G y = ∅ := by simp [CNeighbours,hC]
    have hm := r64_five_five_no_C_margin hc e.symm hx hy he
    unfold WeightedFiveSlack at hm
    rw [he,card_empty] at hm
    have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    linarith
  have hq := r43c_ordinary_five_quarter hc hS hy (fun v e hv => h ⟨v,e,hv⟩)
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r43c_ordinary_five_identity
#print axioms Main7A2.AuditSpecial.r43c_ordinary_five_quarter
#print axioms Main7A2.AuditSpecial.r43c_ordinary_five_sixth
