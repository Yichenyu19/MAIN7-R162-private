import Main7.MatchingDescent
import Main7.DeliveryBridgeD5

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean0R151
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/- Proof bodies inherited from CrossGroupRetainedDegreeLight and
CrossGroupMixedRangeLight; no historical population certificate imports. -/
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

theorem retained_excess_light (hm : M.IsMatching) (E : Finset V)
    (hMV : M.verts=(↑(univ\E) : Set V)) :
    2*edgeCount (G.deleteEdges M.edgeSet)-5*vertexCount (V:=V) =
      defectSum G+(E.card:ℤ) := by
  classical
  let H := G.deleteEdges M.edgeSet
  have hp (v : V) : (H.degree v:ℤ)-5 =
      (G.degree v:ℤ)-6+(if v∈E then 1 else 0) := by
    have h := retained_degree_light hm v
    rw [hMV] at h
    change H.degree v + _ = G.degree v at h
    by_cases hv : v∈E <;> simp [hv] at h ⊢ <;> omega
  have hs : (∑ v : V, ((H.degree v:ℤ)-5))=defectSum G+(E.card:ℤ) := by
    simp_rw [hp,sum_add_distrib]
    rw [← sum_filter]
    simp [defectSum]
  have he : (∑ v : V, ((H.degree v:ℤ)-5))=
      2*edgeCount H-5*vertexCount (V:=V) := by
    unfold edgeCount vertexCount
    rw [sum_sub_distrib]
    have hd : (∑ v : V, (H.degree v:ℤ))=(2*H.edgeFinset.card:ℤ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    rw [hd]
    simp [mul_comm]
  exact he.symm.trans hs

end Main7A2.Lean0R151
#print axioms Main7A2.Lean0R151.retained_degree_light
#print axioms Main7A2.Lean0R151.retained_private_cubic_light
#print axioms Main7A2.Lean0R151.retained_excess_light
