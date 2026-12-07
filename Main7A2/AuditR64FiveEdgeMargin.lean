import Main7A2.AuditR63SinglePEqualClosed
import Main7A2.R39CThreeCleanClosed
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r64_P_subset_good (hc : SevenCritical G) {y : V} (hy : G.degree y = 5) :
    PNeighbours G y ⊆ GoodFiveSlots G y := by
  classical
  intro w hw
  obtain ⟨hwP,e⟩ := mem_filter.mp hw
  have hwF := (mem_fullNeighbours G y w).2 ⟨e,(mem_filter.mp hwP).2.1⟩
  have hL := (five_receiver_iff_one_on_edge hc hy hwF).1 hwP
  exact mem_filter.mpr ⟨hwF,by omega,five_receiver_not_C (mem_filter.mp hwP).2⟩

theorem r64_five_five_no_C_margin (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hC : CNeighbours G y = ∅) : (1/6:ℚ) ≤ WeightedFiveSlack G y := by
  classical
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v ev hv
    have hne : x ≠ v := by intro h; rw [h,hv] at hx; omega
    have h := tight_other_neighbours_full G hc ev (by omega) e.symm hne
    omega
  let F := fullNeighbours G y
  let g := (GoodFiveSlots G y).card
  let m := (MidFiveSlots G y).card
  have hnC (w : V) (hw : w ∈ F) : w ∉ clmzC G := by
    intro h
    have hm : w ∈ CNeighbours G y := mem_filter.mpr ⟨h,((mem_fullNeighbours G y w).1 hw).1⟩
    rw [hC] at hm
    simp at hm
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hsub : insert x F ⊆ G.neighborFinset y := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · subst v; exact (G.mem_neighborFinset y x).2 e.symm
    · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 h).1
  have hup := card_le_card hsub
  rw [card_insert_of_notMem hxF,SimpleGraph.card_neighborFinset_eq_degree,hy] at hup
  have hlo : 3 ≤ F.card := by
    have h := hc.vizing_adjacency e.symm
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + A.card at h
    have hs : A ⊆ F := by
      intro w hw
      obtain ⟨hn,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hn,h7⟩
    have hh := card_le_card hs
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc e hx hy φ
  let A := F.filter (fun w => ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  have hA := five_five_retained_set_card hc e hx φ c
  change F.card ≤ A.card + 1 at hA
  have hAG : A ⊆ GoodFiveSlots G y ∪ MidFiveSlots G y := by
    intro w hw
    obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
    have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
    have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
    have hL := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ c hpx hpy f hf
    by_cases h2 : (lowHits G w).card ≤ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨hwF,h2,hnC w hwF⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hwF,by omega,hnC w hwF⟩)
  have hcard := card_le_card hAG
  have hUnion := card_union_le (GoodFiveSlots G y) (MidFiveSlots G y)
  change (GoodFiveSlots G y ∪ MidFiveSlots G y).card ≤ g+m at hUnion
  have hgm := five_good_mid_card_le (G := G) y
  change g+m ≤ F.card at hgm
  have hcap : 14 ≤ 3*F.card+3*g+m := by
    by_cases h4 : F.card = 4
    · omega
    have h3 : F.card = 3 := by omega
    obtain ⟨s,hsN,hsn⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert x F).card < (G.neighborFinset y).card by
        rw [card_insert_of_notMem hxF,h3,SimpleGraph.card_neighborFinset_eq_degree,hy]; decide)
    have es := (G.mem_neighborFinset y s).1 hsN
    have hsx : s ≠ x := fun h => hsn (by simp [h])
    have hsF : s ∉ F := fun h => hsn (mem_insert_of_mem h)
    have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨es,h⟩)
    have hs6 : G.degree s ≤ 6 := by have h := hc.max_degree_le s; omega
    let l := (fanRoot_adj_of_ne es.symm hsx es.ne.symm).symm
    by_cases hl : φ.colour l = c
    · have hFA : F ⊆ A := by
        intro w hw
        obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
        have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
        have hws : w ≠ s := by intro h; rw [h] at hw7; omega
        let f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
        exact mem_filter.mpr ⟨hw,⟨f,fun h => φ.proper f l hws (h.trans hl.symm)⟩⟩
      have hFAc := card_le_card hFA
      by_cases hg : g = 0
      · have hm : m = 3 := by omega
        have hP := card_le_card (r64_P_subset_good hc hy)
        change (PNeighbours G y).card ≤ g at hP
        have hp0 : (PNeighbours G y).card = 0 := by omega
        have hi := five_weighted_capacity_identity_R42 hc hy hn4
        change clmzCharge G y - (CNeighbours G y).card / (8:ℚ) -
          (PNeighbours G y).card / (2:ℚ) =
          -1 + F.card / (4:ℚ) + g / (4:ℚ) + m / (12:ℚ) at hi
        rw [hC,hp0,h3,hg,hm] at hi
        norm_num at hi
        exact False.elim ((ne_of_gt (five_charge_strict_positive hc hy)) hi)
      · omega
    have hs : G.degree s = 6 := by
      by_contra hn
      exact hl (five_five_other_low_stem hc e hx hy (by omega) hsx φ c hpx hpy l)
    have hgood : A ⊆ GoodFiveSlots G y := by
      intro w hw
      obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
      have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
      have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
      exact mem_filter.mpr ⟨hwF,
        five_five_six_retained_support_good hc e hx hy hxw f.ne hs φ c hpx hpy f hf l hl,
        hnC w hwF⟩
    have hgoodc := card_le_card hgood
    change A.card ≤ g at hgoodc
    omega
  have hq : (14:ℚ) ≤ 3*((fullNeighbours G y).card:ℚ) +
      3*((GoodFiveSlots G y).card:ℚ) + ((MidFiveSlots G y).card:ℚ) := by exact_mod_cast hcap
  have hi := five_weighted_capacity_identity_R42 hc hy hn4
  unfold WeightedFiveSlack
  linarith

theorem r64_two_clean_five_edge_margin (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) {x y : V} (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (1/6:ℚ) ≤ WeightedFiveSlack G y := by
  classical
  by_cases hC : CNeighbours G y = ∅
  · exact r64_five_five_no_C_margin hc e hx hy hC
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hC
  obtain ⟨haC,eya⟩ := mem_filter.mp ha
  have h := r62_two_clean_five_C_margin hc h5 hz e hx hy eya haC
  linarith

theorem r64_two_clean_five_edge_requires_gap (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    2*(ActualFiveReceivers G).card + 2 ≤ (clmzC G).card := by
  classical
  have h5 := all_C5_low_excess hc hS
  have h1 := r64_two_clean_five_edge_margin hc h5 hz e hx hy
  have h2 := r64_two_clean_five_edge_margin hc h5 hz e.symm hy hx
  have hsub : ({x,y} : Finset V) ⊆ FiveVertices G := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
    (fun v hv _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv)
  rw [sum_pair e.ne] at hsum
  have hb := C5_weighted_slack_budget hc h5 (no_parents_low_excess hc hS)
    (no_B_at_low_excess hc hS) hS (fun _ hv => four_charge_nonneg hc hv)
  rw [hz] at hb
  have hq : (1:ℚ) + 2*(ActualFiveReceivers G).card < (clmzC G).card := by linarith
  have hn : 1+2*(ActualFiveReceivers G).card < (clmzC G).card := by exact_mod_cast hq
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r64_P_subset_good
#print axioms Main7A2.AuditSpecial.r64_five_five_no_C_margin
#print axioms Main7A2.AuditSpecial.r64_two_clean_five_edge_margin
#print axioms Main7A2.AuditSpecial.r64_two_clean_five_edge_requires_gap
