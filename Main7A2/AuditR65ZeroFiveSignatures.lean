import Main7A2.AuditR64SaturatedFiveClosed
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r65_full_card_le_five {y : V} (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≤ 5 := by
  have hsub : fullNeighbours G y ⊆ G.neighborFinset y := by
    intro w hw
    exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 hw).1
  have h := card_le_card hsub
  rwa [SimpleGraph.card_neighborFinset_eq_degree,hy] at h

theorem r65_C_subset_full {y : V} : CNeighbours G y ⊆ fullNeighbours G y := by
  intro w hw
  obtain ⟨hwC,e⟩ := mem_filter.mp hw
  exact (mem_fullNeighbours G y w).2 ⟨e,((mem_clmzC G w).1 hwC).1⟩

/-- Below five full neighbours, the ordinary supports partition exactly
into the good and mid classes. Saturated supports no longer occur. -/
theorem r65_nonsaturated_partition (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hf : (fullNeighbours G y).card < 5) :
    CNeighbours G y ∪ (GoodFiveSlots G y ∪ MidFiveSlots G y) =
      fullNeighbours G y := by
  classical
  ext w
  constructor
  · intro hw
    rcases mem_union.mp hw with h | h
    · exact r65_C_subset_full h
    · rcases mem_union.mp h with h | h <;> exact (mem_filter.mp h).1
  · intro hw
    obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    by_cases hC : w ∈ clmzC G
    · exact mem_union_left _ (mem_filter.mpr ⟨hC,eyw⟩)
    have hL : (lowHits G w).card ≤ 3 := by
      by_contra hn
      have hall := r64_saturated_five_all_full hc hy hw (by omega)
      have hN : fullNeighbours G y = G.neighborFinset y := by
        ext u
        constructor
        · intro hu
          exact (G.mem_neighborFinset y u).2 ((mem_fullNeighbours G y u).1 hu).1
        · intro hu
          have e := (G.mem_neighborFinset y u).1 hu
          exact (mem_fullNeighbours G y u).2 ⟨e,hall u e⟩
      rw [hN,SimpleGraph.card_neighborFinset_eq_degree,hy] at hf
      omega
    by_cases h2 : (lowHits G w).card ≤ 2
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hw,h2,hC⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hw,by omega,hC⟩))

theorem r65_nonsaturated_card (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hf : (fullNeighbours G y).card < 5) :
    (CNeighbours G y).card + (GoodFiveSlots G y).card + (MidFiveSlots G y).card =
      (fullNeighbours G y).card := by
  classical
  have hCGM : Disjoint (CNeighbours G y) (GoodFiveSlots G y ∪ MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hw hu
    have hC := (mem_filter.mp hw).1
    rcases mem_union.mp hu with h | h
    · exact (mem_filter.mp h).2.2 hC
    · exact (mem_filter.mp h).2.2 hC
  have hGM : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hw hu
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hu).2.1
    omega
  have h := congrArg Finset.card (r65_nonsaturated_partition hc hy hf)
  rw [card_union_of_disjoint hCGM,card_union_of_disjoint hGM] at h
  omega

/-- The complete physical signature at zero adjusted charge. -/
theorem r65_zero_five_signatures (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hzero : WeightedFiveSlack G y = 0)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4) :
    let f := (fullNeighbours G y).card
    let c := (CNeighbours G y).card
    let g := (GoodFiveSlots G y).card
    let m := (MidFiveSlots G y).card
    let p := (PNeighbours G y).card
    (f = 2 ∧ c = 0 ∧ p = 2) ∨
    (f = 3 ∧ c = 2 ∧ g = 1 ∧ m = 0 ∧ p ≤ 1) ∨
    (f = 4 ∧ c = 4 ∧ p = 0) := by
  classical
  dsimp only
  have hI := five_weighted_capacity_identity_R42 hc hy hn4
  unfold WeightedFiveSlack at hzero
  have hq : 3*((fullNeighbours G y).card:ℚ) + 3*((GoodFiveSlots G y).card:ℚ) +
      (MidFiveSlots G y).card = 12 := by linarith
  have hsig : 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card = 12 := by exact_mod_cast hq
  have hF := five_full_count_ge_two_R41 hc hy
  have hparts := r65_nonsaturated_card hc hy (by omega)
  have hp := card_le_card (r64_P_subset_good hc hy)
  have hgm := five_good_mid_card_le (G := G) y
  by_cases hf : (fullNeighbours G y).card = 2
  · have htwo := five_two_full_two_receivers hc hy hf hn4
    exact Or.inl ⟨hf,by omega,by omega⟩
  have hbad : ¬ ((CNeighbours G y).card = 0 ∧ (PNeighbours G y).card = 0) := by
    rintro ⟨hc0,hp0⟩
    rw [hc0,hp0] at hzero
    norm_num at hzero
    exact (ne_of_gt (five_charge_strict_positive hc hy)) hzero
  omega

theorem r65_two_clean_zero_signatures (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {y : V} (hy : G.degree y = 5) :
    let f := (fullNeighbours G y).card
    let c := (CNeighbours G y).card
    let g := (GoodFiveSlots G y).card
    let m := (MidFiveSlots G y).card
    let p := (PNeighbours G y).card
    (f = 2 ∧ c = 0 ∧ p = 2) ∨
    (f = 3 ∧ c = 2 ∧ g = 1 ∧ m = 0 ∧ p ≤ 1) ∨
    (f = 4 ∧ c = 4 ∧ p = 0) := by
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    (r64_two_clean_no_low_edges_small_gap hc hS hz (by omega) hy).1
  exact r65_zero_five_signatures hc hy (r62_two_clean_equal_slack_zero hc hS hz he hy) h4

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r65_full_card_le_five
#print axioms Main7A2.AuditSpecial.r65_C_subset_full
#print axioms Main7A2.AuditSpecial.r65_nonsaturated_partition
#print axioms Main7A2.AuditSpecial.r65_nonsaturated_card
#print axioms Main7A2.AuditSpecial.r65_zero_five_signatures
#print axioms Main7A2.AuditSpecial.r65_two_clean_zero_signatures
