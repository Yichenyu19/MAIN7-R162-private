import Main7A2.CrossGroupMixedHall
import Main7.HallTransfer

open Finset Main7
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Add a reserved matching to a transversal of the remaining shore.
The output is an actual subgraph matching, not merely a list of pairs. -/
theorem complete_reserved_matching {L Q D : Finset V}
    (hLQ : Disjoint L Q) (hDQ : D⊆Q)
    (hsize : (Q \ D).card=L.card)
    (F : G.Subgraph) (hF : F.IsMatching) (hFV : F.verts=(↑D : Set V))
    (f : ↥L → V) (hf : Function.Injective f)
    (hmem : ∀ a, f a∈Q \ D ∧ G.Adj a (f a)) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=(↑(L∪Q) : Set V) ∧ F≤M := by
  classical
  let J := choiceMatching f (fun a => (hmem a).2)
  have hJ : J.IsMatching := choiceMatching_isMatching f _ hf
    (fun a ha => disjoint_left.mp hLQ ha (mem_sdiff.mp (hmem a).1).1)
  let U := L.attach.image f
  have hUsub : U⊆Q \ D := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    exact (hmem a).1
  have hU : U.card=L.card := by simp [U,card_image_of_injective _ hf]
  have hUeq : U=Q \ D :=
    eq_of_subset_of_card_le hUsub (hsize.trans hU.symm).le
  have hrange : Set.range f=(↑(Q \ D) : Set V) := by
    rw [← hUeq]
    ext v
    simp [U,eq_comm]
  have hJV : J.verts=(↑L : Set V)∪↑(Q \ D) := by
    simp only [J,choiceMatching_verts,hrange]
  have hdis : Disjoint J.support F.support := by
    rw [hJ.support_eq_verts,hF.support_eq_verts,hJV,hFV]
    apply Set.disjoint_left.mpr
    intro v hv hd
    rcases hv with ha|hq
    · exact disjoint_left.mp hLQ ha (hDQ hd)
    · exact (mem_sdiff.mp hq).2 hd
  refine ⟨J⊔F,hJ.sup hF hdis,?_,le_sup_right⟩
  rw [SimpleGraph.Subgraph.verts_sup,hJV,hFV]
  ext v
  simp only [Set.mem_union,mem_coe,mem_union,mem_sdiff]
  constructor
  · rintro ((hl|⟨hq,_⟩)|hd)
    · exact Or.inl hl
    · exact Or.inr hq
    · exact Or.inr (hDQ hd)
  · rintro (hl|hq)
    · exact Or.inl (Or.inl hl)
    · by_cases hd : v∈D
      · exact Or.inr hd
      · exact Or.inl (Or.inr ⟨hq,hd⟩)

/-- Two real disjoint edges give the reserved matching required above. -/
theorem two_edge_reserve {a b c d : V} (e : G.Adj a b) (g : G.Adj c d)
    (hdis : Disjoint ({a,b} : Finset V) {c,d}) :
    ∃ F : G.Subgraph, F.IsMatching ∧
      F.verts=(↑(({a,b} : Finset V)∪{c,d}) : Set V) := by
  let J := G.subgraphOfAdj e
  let K := G.subgraphOfAdj g
  have hJ := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj e
  have hK := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj g
  have hs : Disjoint J.support K.support := by
    simp only [J,K,SimpleGraph.support_subgraphOfAdj]
    apply Set.disjoint_left.mpr
    intro v hv hw
    exact disjoint_left.mp hdis (by simpa using hv) (by simpa using hw)
  refine ⟨J⊔K,hJ.sup hK hs,?_⟩
  rw [SimpleGraph.Subgraph.verts_sup]
  ext v
  simp only [J,K,SimpleGraph.subgraphOfAdj_verts,Set.mem_union,Set.mem_insert_iff,
    Set.mem_singleton_iff,mem_coe,mem_union,mem_insert,mem_singleton]

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.complete_reserved_matching
#print axioms Main7A2.CrossGroupMixed.two_edge_reserve
