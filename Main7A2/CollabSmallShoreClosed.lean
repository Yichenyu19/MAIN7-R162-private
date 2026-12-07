import Main7A2.CollabCutSingleFull
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open SixSupport AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}
variable [DecidableRel (G.deleteEdges J.edgeSet).Adj]

/-- For actual matching deletion, no nonempty omitted shore of size
at most six is possible; size seven with at most one full also closes. -/
theorem actual_small_shore_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hJ : J.IsMatching)
    (hcover : ∀ v, G.degree v = 7 → v ∈ J.verts)
    (hu : (exposed J).card ≤ 1) (density : KernelDensity V)
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ G.deleteEdges J.edgeSet) (hF : EdgeMinimalObstruction F 6)
    (hsize : (univ \ supportVertices F).card ≤ 6 ∨
       ((univ \ supportVertices F).card ≤ 7 ∧
         ((univ \ supportVertices F).filter (· ∈ degreeClass G 7)).card ≤ 1)) :
    supportVertices F = univ := by
  classical
  let H := G.deleteEdges J.edgeSet
  let B := univ \ supportVertices F
  let Q := B.filter (· ∈ degreeClass G 7)
  let T := B.filter (· ∈ matchedFive G J)
  have hQB : Q ⊆ B := filter_subset _ _
  have hTB : T ⊆ B := filter_subset _ _
  have hcap : ∀ v, H.degree v ≤ 6 :=
    degree_deleteMatching_le (k := 6) hJ hc.max_degree_le hcover
  have hex : inducedExcess H 5 univ ≤ 2 + (exposed J).card := by
    rw [matching_excess_exact hJ]
    omega
  have hbudget := small_kernel_cut_budget density hcap hFH hF (degreeClass G 7)
    (matchedFive G J) (exposed J).card hex
    (fun v _ => matching_degree_row hc hmin hJ v)
  have hB : univ \ B = supportVertices F := by ext v; simp [B]
  have hb : (Q.card:ℤ) + edgesBetween H B (univ \ B) ≤ T.card := by
    rw [hB]
    change (Q.card:ℤ) + edgesBetween H B (supportVertices F) +
      (1-(exposed J).card) ≤ T.card at hbudget
    omega
  have hQdeg (v : V) (hv : v ∈ Q) : H.degree v = 6 := by
    have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp hv).2
    obtain ⟨w,ew,_⟩ := hJ (hcover v h7)
    have hd := degree_deleteMatching_at hJ ew
    change H.degree v + 1 = G.degree v at hd
    omega
  have hTdeg (v : V) (hv : v ∈ T) : H.degree v = 4 := by
    obtain ⟨hv5,w,ew⟩ := mem_filter.mp (mem_filter.mp hv).2
    have hd := degree_deleteMatching_at hJ ew
    have h5 := (mem_degreeClass G v 5).1 hv5
    change H.degree v + 1 = G.degree v at hd
    omega
  have hdis : Disjoint Q T := disjoint_left.mpr (fun v hvQ hvT => by
    have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp hvQ).2
    have h5 := (mem_degreeClass G v 5).1 (mem_filter.mp (mem_filter.mp hvT).2).1
    omega)
  by_cases hq0 : Q.card = 0
  · apply actual_kernel_no_full_omission hc hS hmin hJ hcover hu density hFH hF
    apply disjoint_left.mpr
    intro v hv hv7
    have hpos : 0 < Q.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hv7⟩⟩
    omega
  have ht7 : B.card ≤ 7 := by
    rcases hsize with h | h
    · change B.card ≤ 6 at h
      omega
    · exact h.1
  by_cases hq1 : Q.card = 1
  · exfalso
    apply small_cut_single_full (H := H) hTB ht7 hTdeg _ (by omega)
    intro v hv ⟨w,hw,ev⟩
    have h5 := (mem_degreeClass G w 5).1 (mem_filter.mp (mem_filter.mp hw).2).1
    have hfull := retained_full_of_five_neighbour hc hJ (SimpleGraph.deleteEdges_adj.mp ev).1 h5
    have hpart := neighboursIn_sdiff_add H (filter_subset (· ∈ B) (degreeClass G 7)) v
    have he : (degreeClass G 7).filter (· ∈ B) = Q := by
      ext x
      simp [Q,and_comm]
    rw [he] at hpart
    have hi := neighbours_le_card_collab (H := H) Q v
    have hout : degreeClass G 7 \ Q ⊆ univ \ B := by
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro hxB
      exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxB,(mem_sdiff.mp hx).1⟩)
    have hm := collab_neighbours_mono (H := H) hout v
    change 2 ≤ neighboursIn H (degreeClass G 7) v at hfull
    omega
  · exfalso
    have ht6 : B.card ≤ 6 := by
      rcases hsize with h | h
      · exact h
      · change B.card ≤ 7 ∧ Q.card ≤ 1 at h
        omega
    exact small_cut_many_full (H := H) hQB hTB hdis ht6 (by omega) hQdeg hTdeg
      (fun v hv => (collab_neighbours_mono (H := H) (show T ⊆ matchedFive G J from
        fun x hx => (mem_filter.mp hx).2) v).trans
        (matched_five_row hc hS hmin (mem_filter.mp hv).2)) hb

end Main7A2.Collab
#print axioms Main7A2.Collab.actual_small_shore_closed
