import Main7A2.CollabSmallShoreClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}
variable [DecidableRel (G.deleteEdges J.edgeSet).Adj]

/-- The saturated seven-shore boundary: all three original seven
vertices are universal internally, hence none of them can be a
good full neighbour of a retained five-five edge. -/
theorem seven_shore_three_full (hc : SevenCritical G)
    (hJ : J.IsPerfectMatching) {B Q T : Finset V}
    (hB : B.card = 7) (hQ : Q.card = 3) (hT : T.card = 4)
    (hQB : Q ⊆ B) (hTB : T ⊆ B) (hdis : Disjoint Q T)
    (h7 : ∀ v ∈ Q, G.degree v = 7)
    (h5 : ∀ v ∈ T, G.degree v = 5)
    (hz : edgesBetween (G.deleteEdges J.edgeSet) B (univ \ B) = 0) : False := by
  classical
  let H := G.deleteEdges J.edgeSet
  let C := univ \ B
  have hzero (v : V) (hv : v ∈ B) : neighboursIn H C v = 0 := by
    have h := single_le_sum (fun w _ => cut_row_nonneg (H := H) B w) hv
    change neighboursIn H C v ≤ edgesBetween H B C at h
    have hn := cut_row_nonneg (H := H) B v
    change edgesBetween H B C = 0 at hz
    change 0 ≤ neighboursIn H C v at hn
    omega
  have hinside (v : V) (hv : v ∈ B) : H.neighborFinset v ⊆ B := by
    intro w hw
    by_contra hn
    have he := (H.mem_neighborFinset v w).1 hw
    have hw' : w ∈ C.filter (H.Adj v) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,he⟩
    have hp := card_pos.mpr ⟨w,hw'⟩
    have hh := hzero v hv
    rw [r35c_neighboursIn_card] at hh
    omega
  have hfull (v : V) (hv : v ∈ Q) : ∀ w ∈ B, w ≠ v → H.Adj v w := by
    have hd := degree_deletePerfectMatching hJ v
    change H.degree v + 1 = G.degree v at hd
    have h6 : H.degree v = 6 := by rw [h7 v hv] at hd; omega
    have hs : H.neighborFinset v ⊆ B.erase v := by
      intro w hw
      exact mem_erase.mpr ⟨((H.mem_neighborFinset v w).1 hw).ne.symm,hinside v (hQB hv) hw⟩
    have he := eq_of_subset_of_card_le hs (by
      rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem (hQB hv),hB,h6])
    intro w hw hne
    exact (H.mem_neighborFinset v w).1 (he.symm ▸ mem_erase.mpr ⟨hne,hw⟩)
  have hBT : Q ∪ T = B := by
    apply eq_of_subset_of_card_le (union_subset hQB hTB)
    rw [card_union_of_disjoint hdis,hQ,hT,hB]
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
  have hd := degree_deletePerfectMatching hJ y
  change H.degree y + 1 = G.degree y at hd
  have hy4 : H.degree y = 4 := by rw [h5 y hy] at hd; omega
  obtain ⟨x,hx,eyx⟩ : ∃ x ∈ T, H.Adj y x := by
    by_contra hn
    have hs : H.neighborFinset y ⊆ Q := by
      intro w hw
      have hwB := hinside y (hTB hy) hw
      rw [← hBT] at hwB
      rcases mem_union.mp hwB with h | h
      · exact h
      · exact False.elim (hn ⟨w,h,(H.mem_neighborFinset y w).1 hw⟩)
    have h := card_le_card hs
    rw [SimpleGraph.card_neighborFinset_eq_degree,hy4,hQ] at h
    omega
  let S := GoodPairSlots G x y
  have hgood := r68c_nearGoodFiveFive_proved hc x y
    (SimpleGraph.deleteEdges_adj.mp eyx).1.symm (h5 x hx) (h5 y hy)
  change 3 ≤ S.card at hgood
  have hnotQ (v : V) (hv : v ∈ S) : v ∉ Q := by
    intro hvQ
    have hsub : T ⊆ lowHits G v := by
      intro w hw
      have hn : w ≠ v := fun he => disjoint_left.mp hdis hvQ (he ▸ hw)
      have ew := hfull v hvQ w (hTB hw) hn
      exact (mem_lowHits G v w).2 ⟨(SimpleGraph.deleteEdges_adj.mp ew).1,by rw [h5 w hw]⟩
    have hgoodsub : lowHits G v ⊆ ({x,y}:Finset V) := (mem_filter.mp hv).2
    have hh := card_le_card (hsub.trans hgoodsub)
    rw [hT,card_pair eyx.ne.symm] at hh
    omega
  have hSC : S ⊆ C.filter (G.Adj y) := by
    intro v hv
    have he := (mem_fullNeighbours G y v).1 (mem_filter.mp hv).1
    have hn : v ∉ B := by
      intro hvB
      rw [← hBT] at hvB
      rcases mem_union.mp hvB with h | h
      · exact hnotQ v hv h
      · have hh := h5 v h
        omega
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,he.1⟩
  have hcount := card_le_card hSC
  have hl := (retained_matching_count hJ.1 C y).1
  have hzero' := hzero y (hTB hy)
  rw [r35c_neighboursIn_card G C y,hzero'] at hl
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.seven_shore_three_full
