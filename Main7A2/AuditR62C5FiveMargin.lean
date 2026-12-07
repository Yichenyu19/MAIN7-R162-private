import Main7A2.AuditR61FiveStrictPositive
import Main7A2.R37CTerminalSlots
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A C neighbour of a five vertex with a five neighbour consumes
the unique common-coloured stem, in the two-clean region. -/
theorem r62_two_clean_five_C_margin (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2)
    {x y a : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (eya : G.Adj y a) (ha : a ∈ clmzC G) :
    (1/4 : ℚ) ≤ WeightedFiveSlack G y := by
  classical
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v ev hv
    have hne : x ≠ v := by intro h; rw [h,hv] at hx; omega
    have h := tight_other_neighbours_full G hc ev (by omega) e.symm hne
    omega
  let F := fullNeighbours G y
  have ha7 := ((mem_clmzC G a).1 ha).1
  have haF : a ∈ F := (mem_fullNeighbours G y a).2 ⟨eya,ha7⟩
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hsub : insert x F ⊆ G.neighborFinset y := by
    intro v hv
    rcases mem_insert.mp hv with h | h
    · subst v
      exact (G.mem_neighborFinset y x).2 e.symm
    · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 h).1
  have hFup := card_le_card hsub
  rw [card_insert_of_notMem hxF,SimpleGraph.card_neighborFinset_eq_degree,hy] at hFup
  have hFlo : 3 ≤ F.card := by
    have h := hc.vizing_adjacency e.symm
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
    change 8 ≤ G.degree x + A.card at h
    have hAF : A ⊆ F := by
      intro w hw
      obtain ⟨hn,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hn,h7⟩
    have hh := card_le_card hAF
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc e hx hy φ
  obtain ⟨f,hf⟩ := C5_two_clean_triangle_on_stem hc h5 hz e hx hy eya ha φ c hpx hpy
  have retained {w : V} (hw : w ∈ F.erase a) :
      ∃ j : (FanRoot G x y).Adj y w, φ.colour j ≠ c ∧ w ∉ clmzC G := by
    obtain ⟨hwa,hwF⟩ := mem_erase.mp hw
    obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hwF
    have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
    let j := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    have hj : φ.colour j ≠ c := fun h => φ.proper j f hwa (h.trans hf.symm)
    have hnC : w ∉ clmzC G := by
      intro h
      obtain ⟨j',hj'⟩ := C5_two_clean_triangle_on_stem hc h5 hz e hx hy ew h φ c hpx hpy
      exact hj hj'
    exact ⟨j,hj,hnC⟩
  have hN : (F.erase a).card + 1 = F.card := card_erase_add_one haF
  have hcap : 15 ≤ 3*F.card + 3*(GoodFiveSlots G y).card + (MidFiveSlots G y).card := by
    by_cases h4 : F.card = 4
    · have hgm : F.erase a ⊆ GoodFiveSlots G y ∪ MidFiveSlots G y := by
        intro w hw
        obtain ⟨j,hj,hnC⟩ := retained hw
        have hwF := (mem_erase.mp hw).2
        have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
        have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
        have hL := five_five_retained_lowHits_le_three hc e hx hy hxw j.ne φ c hpx hpy j hj
        by_cases h2 : (lowHits G w).card ≤ 2
        · exact mem_union_left _ (mem_filter.mpr ⟨hwF,h2,hnC⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hwF,by omega,hnC⟩)
      have h := card_le_card hgm
      have h' := card_union_le (GoodFiveSlots G y) (MidFiveSlots G y)
      omega
    have hF3 : F.card = 3 := by omega
    obtain ⟨s,hs,hsn⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert x F).card < (G.neighborFinset y).card by
        rw [card_insert_of_notMem hxF,hF3,SimpleGraph.card_neighborFinset_eq_degree,hy]; decide)
    have es := (G.mem_neighborFinset y s).1 hs
    have hsx : s ≠ x := fun h => hsn (by simp [h])
    have hsF : s ∉ F := fun h => hsn (mem_insert_of_mem h)
    have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨es,h⟩)
    have hs4 := hn4 s es
    have hs5 : G.degree s ≠ 5 := fun h =>
      two_clean_five_two_five_no_C hc h5 hz e es hx hy h hsx eya ha
    have hsum := critical_adj_degree_sum G hc es
    have hmax := hc.max_degree_le s
    have hs6 : G.degree s = 6 := by omega
    let l := (fanRoot_adj_of_ne es.symm hsx es.ne.symm).symm
    have hsa : s ≠ a := by intro h; rw [h,ha7] at hs6; omega
    have hl : φ.colour l ≠ c := fun h => φ.proper l f hsa (h.trans hf.symm)
    have hgood : F.erase a ⊆ GoodFiveSlots G y := by
      intro w hw
      obtain ⟨j,hj,hnC⟩ := retained hw
      have hwF := (mem_erase.mp hw).2
      have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
      have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
      have hL := five_five_six_retained_support_good hc e hx hy hxw j.ne hs6 φ c hpx hpy j hj l hl
      exact mem_filter.mpr ⟨hwF,hL,hnC⟩
    have h := card_le_card hgood
    omega
  have hq : (15:ℚ) ≤ 3*((fullNeighbours G y).card:ℚ) +
      3*((GoodFiveSlots G y).card:ℚ) + ((MidFiveSlots G y).card:ℚ) := by
    exact_mod_cast hcap
  have he := five_weighted_capacity_identity_R42 hc hy hn4
  unfold WeightedFiveSlack
  linarith

/-- Every five vertex outside the two receiver owner sets
has at least one twelfth of genuinely unallocated charge. -/
theorem r62_unowned_five_slack (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5)
    (hC : CNeighbours G y = ∅) (hP : PNeighbours G y = ∅) :
    (1/12 : ℚ) ≤ WeightedFiveSlack G y := by
  classical
  by_cases h4 : ∃ v, G.Adj y v ∧ G.degree v = 4
  · obtain ⟨v,e,hv⟩ := h4
    have h := five_payment_tight_45_margin_R43 hc hv hy e.symm
    unfold WeightedFiveSlack
    linarith
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := fun v e h => h4 ⟨v,e,h⟩
  have hpos := five_charge_strict_positive hc hy
  have he := five_weighted_capacity_identity_R42 hc hy hn4
  have hq : (12:ℚ) < 3*((fullNeighbours G y).card:ℚ) +
      3*((GoodFiveSlots G y).card:ℚ) + ((MidFiveSlots G y).card:ℚ) := by
    simp [hC,hP] at he
    linarith
  have hn : 12 < 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card := by exact_mod_cast hq
  have hq' : (13:ℚ) ≤ 3*((fullNeighbours G y).card:ℚ) +
      3*((GoodFiveSlots G y).card:ℚ) + ((MidFiveSlots G y).card:ℚ) := by
    exact_mod_cast (show 13 ≤ 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card by omega)
  unfold WeightedFiveSlack
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62_two_clean_five_C_margin
#print axioms Main7A2.AuditSpecial.r62_unowned_five_slack
