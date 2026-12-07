import Main7A2.AuditR64FiveEdgeMargin
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A C-free five owner with a private receiver and no low neighbour
either has exactly two private full supports, or pays extra.
At a quarter of slack the only remaining signature is (3,2,0). -/
theorem r64_C_free_P_small_slack (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hC : CNeighbours G y = ∅)
    (hP : (PNeighbours G y).Nonempty)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (hb : WeightedFiveSlack G y ≤ 1/4) :
    (2 ≤ (PNeighbours G y).card) ∨
      ((fullNeighbours G y).card = 3 ∧ (GoodFiveSlots G y).card = 2 ∧
        (MidFiveSlots G y).card = 0 ∧ WeightedFiveSlack G y = 1/4) := by
  classical
  let F := fullNeighbours G y
  let g := (GoodFiveSlots G y).card
  let m := (MidFiveSlots G y).card
  have hf := five_full_count_ge_two_R41 hc hy
  change 2 ≤ F.card at hf
  by_cases hF2 : F.card = 2
  · exact Or.inl (five_two_full_two_receivers hc hy hF2 hn4)
  right
  have hpc := card_le_card (r64_P_subset_good hc hy)
  have hpp := card_pos.mpr hP
  change (PNeighbours G y).card ≤ g at hpc
  have hg : 1 ≤ g := by omega
  have hnoc (w : V) (hw : w ∈ F) : w ∉ clmzC G := by
    intro h
    have hm : w ∈ CNeighbours G y :=
      mem_filter.mpr ⟨h,((mem_fullNeighbours G y w).1 hw).1⟩
    rw [hC] at hm
    simp at hm
  have hid := five_weighted_capacity_identity_R42 hc hy hn4
  change WeightedFiveSlack G y = -1 + F.card / (4:ℚ) + g / (4:ℚ) + m / (12:ℚ) at hid
  have hq : (3:ℚ)*F.card+3*g+m ≤ 15 := by linarith
  have hcap : 3*F.card+3*g+m ≤ 15 := by exact_mod_cast hq
  have hF34 : F.card = 3 ∨ F.card = 4 := by omega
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
  by_cases hF4 : F.card = 4
  · obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
    have e := (G.mem_neighborFinset y x).1 hxN
    have hns := five_four_full_two_nonsaturated hc e.symm hx hy hF4
    have hsub : ((fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 3)) ⊆
        GoodFiveSlots G y ∪ MidFiveSlots G y := by
      intro w hw
      obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
      by_cases h2 : (lowHits G w).card ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hwF,h2,hnoc w hwF⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hwF,by omega,hnoc w hwF⟩)
    have h := card_le_card hsub
    have hh := card_union_le (GoodFiveSlots G y) (MidFiveSlots G y)
    change (GoodFiveSlots G y ∪ MidFiveSlots G y).card ≤ g+m at hh
    omega
  have hf3 : F.card = 3 := hF34.resolve_right hF4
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
  change 2 ≤ g at hh
  have hg2 : g = 2 := by omega
  have hm0 : m = 0 := by omega
  refine ⟨hf3,hg2,hm0,?_⟩
  rw [hf3,hg2,hm0] at hid
  norm_num at hid
  exact hid

theorem r64_two_clean_no_low_edges_small_gap (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card+1)
    {y : V} (hy : G.degree y = 5) :
    (∀ w, G.Adj y w → G.degree w ≠ 4) ∧
    (∀ w, G.Adj y w → G.degree w ≠ 5) := by
  constructor
  · intro w e hw
    have h := r62_two_clean_tight45_requires_gap hc hS hz hw hy e.symm
    omega
  · intro w e hw
    have h := r64_two_clean_five_edge_requires_gap hc hS hz e hy hw
    omega

theorem r64_two_clean_single_P_three (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1) (hk : (clmzC G).card = 3)
    {w y : V} (hw : w ∈ ActualFiveReceivers G) (hy : G.degree y = 5) (e : G.Adj w y) :
    (fullNeighbours G y).card = 3 ∧ (GoodFiveSlots G y).card = 2 ∧
      (MidFiveSlots G y).card = 0 ∧ WeightedFiveSlack G y = 1/4 := by
  classical
  have hC := r62_single_P_owner_no_C hc (all_C5_low_excess hc hS) hz hp hw hy e
  have hP : (PNeighbours G y).Nonempty := ⟨w,mem_filter.mpr ⟨hw,e.symm⟩⟩
  obtain ⟨hn4,hn5⟩ := r64_two_clean_no_low_edges_small_gap hc hS hz (by omega) hy
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hz,hk,hp] at hb
  have hm : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
  have hsum := single_le_sum (f := WeightedFiveSlack G)
    (fun v hv => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv) hm
  have hlocal : WeightedFiveSlack G y ≤ 1/4 := by norm_num at hb; linarith
  have h := r64_C_free_P_small_slack hc hy hC hP hn4 hn5 hlocal
  have hcard := card_le_card (show PNeighbours G y ⊆ ActualFiveReceivers G from filter_subset _ _)
  exact h.resolve_left (fun h' => by omega)

/-- The entire remaining budget is used by the unique P owner
when (k,p)=(3,1); all other five owners have zero slack. -/
theorem r64_single_P_three_other_zero (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1) (hk : (clmzC G).card = 3)
    {w y v : V} (hw : w ∈ ActualFiveReceivers G) (hy : G.degree y = 5) (e : G.Adj w y)
    (hv : G.degree v = 5) (hyv : y ≠ v) : WeightedFiveSlack G v = 0 := by
  classical
  have hyq := (r64_two_clean_single_P_three hc hS hz hp hk hw hy e).2.2.2
  have hsub : ({y,v} : Finset V) ⊆ FiveVertices G := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
    (fun x hx _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hx)
  rw [sum_pair hyv] at hs
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hz,hk,hp] at hb
  have hv0 := weighted_five_slack_nonneg hc (five_weighted_capacity_all hc)
    (show v ∈ FiveVertices G from mem_filter.mpr ⟨mem_univ _,hv⟩)
  norm_num at hb
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r64_C_free_P_small_slack
#print axioms Main7A2.AuditSpecial.r64_two_clean_no_low_edges_small_gap
#print axioms Main7A2.AuditSpecial.r64_two_clean_single_P_three
#print axioms Main7A2.AuditSpecial.r64_single_P_three_other_zero
