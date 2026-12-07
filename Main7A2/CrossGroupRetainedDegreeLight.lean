import Main7A2.CrossGroupMixedPopulationMatching
import Main7.MatchingDescent
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- Lightweight R69 degree identity, avoiding the unrelated certificate imports. -/
theorem retained_degree_light (hm : M.IsMatching) (v : V) :
    (G.deleteEdges M.edgeSet).degree v + (if v∈M.verts then 1 else 0) = G.degree v := by
  classical
  by_cases hv : v∈M.verts
  · obtain ⟨w,e,_⟩ := hm hv
    simpa [hv] using degree_deleteMatching_at hm e
  · have he : (G.deleteEdges M.edgeSet).neighborFinset v=G.neighborFinset v := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
      exact ⟨And.left,fun e => ⟨e,fun h => hv (M.edge_vert h)⟩⟩
    simp only [hv,if_false,add_zero,← SimpleGraph.card_neighborFinset_eq_degree,he]

theorem retained_classes_light (hc : SevenCritical G)
    (hm : M.IsMatching) (E : Finset V) (hE : ∀ v∈E, G.degree v=6)
    (hMV : M.verts=(↑(univ\E) : Set V))
    (hmin : ∀ v, 4≤G.degree v) (v : V) :
    let H := G.deleteEdges M.edgeSet
    (3≤H.degree v ∧ H.degree v≤6) ∧
    (H.degree v=3 ↔ G.degree v=4) ∧
    (H.degree v=4 ↔ G.degree v=5) ∧
    (H.degree v=6 ↔ G.degree v=7 ∨ v∈E) := by
  classical
  dsimp only
  have h := retained_degree_light hm v
  rw [hMV] at h
  have hlo := hmin v
  have hhi := hc.max_degree_le v
  by_cases hv : v∈E
  · have he := hE v hv
    simp [mem_sdiff,hv] at h ⊢
    omega
  · simp [mem_sdiff,hv] at h ⊢
    omega


/-- Any physical row loses at most one neighbour under matching deletion. -/
theorem retained_row_loss_light (hm : M.IsMatching) (A : Finset V) (v : V) :
    (A.filter (G.Adj v)).card ≤
      (A.filter ((G.deleteEdges M.edgeSet).Adj v)).card+1 := by
  classical
  by_cases hv : v∈M.verts
  · obtain ⟨w,e,_⟩ := hm hv
    have hs : (A.filter (G.Adj v)).erase w ⊆ A.filter ((G.deleteEdges M.edgeSet).Adj v) := by
      intro u hu
      obtain ⟨hne,hua,ev⟩ := mem_erase.mp hu |>.imp id mem_filter.mp
      exact mem_filter.mpr ⟨hua,SimpleGraph.deleteEdges_adj.mpr ⟨ev,fun h =>
        hne (hm.eq_of_adj_left (SimpleGraph.Subgraph.mem_edgeSet.mp h) e)⟩⟩
    have h := card_le_card hs
    by_cases hw : w∈A.filter (G.Adj v)
    · have hh := card_erase_add_one hw
      omega
    · rw [erase_eq_of_notMem hw] at h
      omega
  · have hs : A.filter (G.Adj v) ⊆ A.filter ((G.deleteEdges M.edgeSet).Adj v) := by
      intro u hu
      obtain ⟨hua,e⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨hua,SimpleGraph.deleteEdges_adj.mpr ⟨e,fun h =>
        hv (M.edge_vert (SimpleGraph.Subgraph.mem_edgeSet.mp h))⟩⟩
    have h := card_le_card hs
    omega

/-- A private original support survives when at most two of a quartic's
four neighbours are shared with other original quartics. -/
theorem retained_private_cubic_light (hm : M.IsMatching) (a : V)
    (ha : G.degree a=4)
    (hshare : ((G.neighborFinset a).filter
      (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) :
    ∃ q, (G.deleteEdges M.edgeSet).Adj a q ∧
      ∀ b, G.degree b=4 → (G.deleteEdges M.edgeSet).Adj q b → b=a := by
  classical
  let B := (G.neighborFinset a).filter
    (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)
  let P := (G.neighborFinset a)\B
  have hB : B⊆G.neighborFinset a := filter_subset _ _
  have hs := card_sdiff_add_card_eq_card hB
  rw [G.card_neighborFinset_eq_degree,ha] at hs
  have hP : 2≤P.card := by
    change P.card+B.card=4 at hs
    change B.card≤2 at hshare
    omega
  have hfilter : P.filter (G.Adj a)=P := by
    ext q
    simp only [mem_filter]
    exact ⟨And.left,fun h => ⟨h,(G.mem_neighborFinset _ _).1 (mem_sdiff.mp h).1⟩⟩
  have hr := retained_row_loss_light hm P a
  rw [hfilter] at hr
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(P.filter ((G.deleteEdges M.edgeSet).Adj a)).card by omega)
  obtain ⟨hqP,eq⟩ := mem_filter.mp hq
  refine ⟨q,eq,?_⟩
  intro b hb eb
  by_contra hne
  exact (mem_sdiff.mp hqP).2 (mem_filter.mpr ⟨(mem_sdiff.mp hqP).1,b,hb,hne,
    (SimpleGraph.deleteEdges_adj.mp eb).1.symm⟩)

/-- Derive retained private cubic support from the original quartic geometry,
not from six-criticality of the host (which is not yet established). -/
theorem actual_retained_private_light (hc : SevenCritical G)
    (hm : M.IsMatching) (E : Finset V) (hE : ∀ v∈E, G.degree v=6)
    (hMV : M.verts=(↑(univ\E) : Set V))
    (hmin : ∀ v, 4≤G.degree v)
    (hfull : ∀ a, G.degree a≤5 → ∀ q, G.Adj a q → G.degree q=7)
    (hshare : ∀ a, G.degree a=4 → ((G.neighborFinset a).filter
      (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) :
    let H := G.deleteEdges M.edgeSet
    ∀ a, H.degree a=3 → ∃ q, H.degree q=6 ∧ H.Adj a q ∧
      ∀ b, H.degree b=3 → H.Adj q b → b=a := by
  dsimp only
  intro a ha
  have h4 := (retained_classes_light hc hm E hE hMV hmin a).2.1.mp ha
  obtain ⟨q,e,hp⟩ := retained_private_cubic_light hm a h4 (hshare a h4)
  have h7 := hfull a (by omega) q (SimpleGraph.deleteEdges_adj.mp e).1
  have h6 := (retained_classes_light hc hm E hE hMV hmin q).2.2.2.mpr (Or.inl h7)
  exact ⟨q,h6,e,fun b hb eb => hp b
    ((retained_classes_light hc hm E hE hMV hmin b).2.1.mp hb) eb⟩


end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.retained_degree_light
#print axioms Main7A2.CrossGroupMixed.retained_classes_light

#print axioms Main7A2.CrossGroupMixed.retained_row_loss_light
#print axioms Main7A2.CrossGroupMixed.retained_private_cubic_light
#print axioms Main7A2.CrossGroupMixed.actual_retained_private_light
