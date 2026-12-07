import Main7A2.AuditR62C5PhysicalP
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r62_two_clean_equal_slack_zero (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {y : V} (hy : G.degree y = 5) : WeightedFiveSlack G y = 0 := by
  classical
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hz] at hb
  have hq : ((clmzC G).card : ℚ) = 2*(ActualFiveReceivers G).card := by exact_mod_cast he
  have hm : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
  have hnon {v : V} (hv : v ∈ FiveVertices G) := weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv
  have hs := single_le_sum (f := WeightedFiveSlack G) (fun v hv => hnon hv) hm
  linarith [hnon hm]

theorem r62_single_P_equal_owner_no_five (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {w t : V} (hw : w ∈ ActualFiveReceivers G) (ht : G.degree t = 5)
    (hwt : G.Adj w t) :
    ∀ v, G.Adj t v → G.degree v ≠ 5 := by
  classical
  obtain ⟨ha,hu⟩ := r62_two_clean_equal_owner_cover hc hS hz he
  intro v ev hv
  have hvF : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
  have hvC : CNeighbours G v = ∅ := by
    by_contra hn
    have hnc : (CNeighbours G v).Nonempty := nonempty_iff_ne_empty.mpr hn
    have hmem : v ∈ FiveWithCAndFive G := mem_filter.mpr ⟨hvF,hnc,t,ev,ht⟩
    rw [ha] at hmem
    simp at hmem
  have hvP : (PNeighbours G v).Nonempty := by
    by_contra hn
    have hmem : v ∈ UnownedFive G := mem_filter.mpr ⟨hvF,hvC,not_nonempty_iff_eq_empty.mp hn⟩
    rw [hu] at hmem
    simp at hmem
  obtain ⟨u,hum⟩ := hvP
  obtain ⟨huP,evu⟩ := mem_filter.mp hum
  have hwu := card_le_one.mp (by omega : (ActualFiveReceivers G).card ≤ 1) w hw u huP
  subst u
  obtain ⟨_,hw7,s,hs,hL⟩ := mem_filter.mp hw
  have hvL := (mem_lowHits G w v).2 ⟨evu.symm,by omega⟩
  have htL := (mem_lowHits G w t).2 ⟨hwt,by omega⟩
  rw [hL,mem_singleton] at hvL htL
  exact ev.ne (htL.trans hvL.symm)

/-- A zero-slack five vertex without C or nonfull low neighbours
has exactly two full neighbours. P neighbours are allowed. -/
theorem r62_zero_no_C_no_five_two_full (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hz : WeightedFiveSlack G y = 0)
    (hC : CNeighbours G y = ∅)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (fullNeighbours G y).card = 2 := by
  classical
  let F := fullNeighbours G y
  have hnoc (w : V) (hw : w ∈ F) : w ∉ clmzC G := by
    intro h
    have hm : w ∈ CNeighbours G y :=
      mem_filter.mpr ⟨h,((mem_fullNeighbours G y w).1 hw).1⟩
    rw [hC] at hm
    simp at hm
  have hid := five_weighted_capacity_identity_R42 hc hy hn4
  unfold WeightedFiveSlack at hz
  have hq : 3*((fullNeighbours G y).card : ℚ) +
      3*((GoodFiveSlots G y).card : ℚ) + ((MidFiveSlots G y).card : ℚ) = 12 := by linarith
  have hsig : 3*F.card + 3*(GoodFiveSlots G y).card + (MidFiveSlots G y).card = 12 := by
    exact_mod_cast hq
  have hf := five_full_count_ge_two_R41 hc hy
  change 2 ≤ F.card at hf
  by_contra hn
  change F.card ≠ 2 at hn
  have hF : F.card = 3 ∨ F.card = 4 := by omega
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  have hFS : F ∪ S = G.neighborFinset y := by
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
  have hcFS := congrArg Finset.card hFS
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hy] at hcFS
  obtain ⟨x,hxS⟩ := card_pos.mp (show 0 < S.card by omega)
  by_cases hf4 : F.card = 4
  · obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
    have e := (G.mem_neighborFinset y x).1 hxN
    have hns := five_four_full_two_nonsaturated hc e.symm hx hy hf4
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 3)).card by omega)
    obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
    by_cases h2 : (lowHits G w).card ≤ 2
    · have hm : w ∈ GoodFiveSlots G y := mem_filter.mpr ⟨hwF,h2,hnoc w hwF⟩
      have hp := card_pos.mpr (show (GoodFiveSlots G y).Nonempty from ⟨w,hm⟩)
      omega
    · have hm : w ∈ MidFiveSlots G y := mem_filter.mpr ⟨hwF,by omega,hnoc w hwF⟩
      have hp := card_pos.mpr (show (MidFiveSlots G y).Nonempty from ⟨w,hm⟩)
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
  have hh := five_two_six_two_small hc
    (show TwoSixPaymentRoot G x y s from ⟨eyx.symm,hx,hy,hs,hsx,l,by change 3 ≤ F.card; omega⟩)
  have he : SmallFiveSupports G y = GoodFiveSlots G y := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwF,hwL,hnoc w hwF⟩
    · intro hw
      obtain ⟨hwF,hwL,_⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwF,hwL⟩
  rw [he] at hh
  omega

theorem r62_single_P_equal_owner_two_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {w t : V} (hw : w ∈ ActualFiveReceivers G) (ht : G.degree t = 5)
    (hwt : G.Adj w t) : (fullNeighbours G t).card = 2 := by
  have h4 : ∀ v, G.Adj t v → G.degree v ≠ 4 := by
    intro v ev hv
    have h := r62_two_clean_tight45_requires_gap hc hS hz hv ht ev.symm
    omega
  exact r62_zero_no_C_no_five_two_full hc ht
    (r62_two_clean_equal_slack_zero hc hS hz he ht)
    (r62_single_P_owner_no_C hc (all_C5_low_excess hc hS) hz hp hw ht hwt)
    h4 (r62_single_P_equal_owner_no_five hc hS hz hp he hw ht hwt)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62_two_clean_equal_slack_zero
#print axioms Main7A2.AuditSpecial.r62_single_P_equal_owner_no_five
#print axioms Main7A2.AuditSpecial.r62_zero_no_C_no_five_two_full
#print axioms Main7A2.AuditSpecial.r62_single_P_equal_owner_two_full
