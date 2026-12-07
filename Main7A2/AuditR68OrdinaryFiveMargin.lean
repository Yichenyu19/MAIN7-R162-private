import Main7A2.AuditR68OrdinaryGateway
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r68_C_neighbours_empty (hC : clmzC G = ∅) (y : V) :
    CNeighbours G y = ∅ := by simp [CNeighbours,hC]

/-- An exact useful partition of the five-star when there is no
four- or five-neighbour. -/
theorem r68_five_six_full_partition (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (fullNeighbours G y).card +
      ((G.neighborFinset y).filter (fun v => G.degree v = 6)).card = 5 := by
  classical
  let F := fullNeighbours G y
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
      have h4 := hn4 v ev
      have h5 := hn5 v ev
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
  have h := congrArg Finset.card he
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hy] at h
  exact h

/-- All the independent-five charge levels needed in the ordinary
region, obtained from exact slot identity and saturated support
closure rather than an external discharging lemma. -/
theorem r68_independent_five_charge_levels (hc : SevenCritical G)
    (hC : clmzC G = ∅)
    {y : V} (hy : G.degree y = 5)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    let f := (fullNeighbours G y).card
    (f = 5 ∧ (1/4:ℚ) ≤ clmzCharge G y) ∨
    ((f = 3 ∨ f = 4) ∧ (1/3:ℚ) ≤ clmzCharge G y) ∨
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

theorem r68_independent_five_ge_quarter (hc : SevenCritical G)
    (hC : clmzC G = ∅) {y : V} (hy : G.degree y = 5)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (1/4:ℚ) ≤ clmzCharge G y := by
  by_cases h4 : ∃ x, G.Adj x y ∧ G.degree x = 4
  · obtain ⟨x,e,hx⟩ := h4
    have h := tight_45_five_ge_one G hc hx hy e
    linarith
  have h := r68_independent_five_charge_levels hc hC hy
    (fun v e hv => h4 ⟨v,e.symm,hv⟩) hn5
  dsimp only at h
  rcases h with h | h | h <;> linarith [h.2]

theorem r68_ordinary_five_ge_sixth (hc : SevenCritical G)
    (hC : clmzC G = ∅) {y : V} (hy : G.degree y = 5) :
    (1/6:ℚ) ≤ clmzCharge G y := by
  by_cases h5 : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h5
    have h := r64_five_five_no_C_margin hc e hx hy (r68_C_neighbours_empty hC y)
    unfold WeightedFiveSlack at h
    have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
    rw [r68_C_neighbours_empty hC y,card_empty] at h
    linarith
  have h := r68_independent_five_ge_quarter hc hC hy (fun v e hv => h5 ⟨v,e.symm,hv⟩)
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r68_C_neighbours_empty
#print axioms Main7A2.AuditSpecial.r68_five_six_full_partition
#print axioms Main7A2.AuditSpecial.r68_independent_five_charge_levels
#print axioms Main7A2.AuditSpecial.r68_independent_five_ge_quarter
#print axioms Main7A2.AuditSpecial.r68_ordinary_five_ge_sixth
