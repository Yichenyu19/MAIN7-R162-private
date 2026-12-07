import Main7A2.CollabReserveActual
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}

/-- A physical odd component either contains the sole exposed point,
or has a matching edge into the removed vertex set. -/
theorem near_odd_witness (hm : M.IsMatching) {a : V}
    (hverts : M.verts = {v : V | v ≠ a}) {U : Set V}
    (c : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents) :
    ∃ w ∈ U ∪ {a}, ∃ v : ((⊤ : G.Subgraph).deleteVerts U).verts,
      v ∈ c.val.supp ∧ (M.Adj v w ∨ ((v : V) = a ∧ w = a)) := by
  classical
  by_contra! h
  have hMmatch : (M.induce (Subtype.val '' c.val.supp)).IsMatching := by
    intro v hv
    obtain ⟨⟨v', hv'⟩, ⟨hv, rfl⟩⟩ := hv
    have hvne : v' ≠ a := by
      intro he
      exact (h a (Or.inr rfl) ⟨v',hv'⟩ hv).2 he rfl
    have hvM : v' ∈ M.verts := by rw [hverts]; exact hvne
    obtain ⟨w,hw⟩ := hm hvM
    use w
    have hwnu : w ∉ U := fun hw' => (h w (Or.inl hw') ⟨v',hv'⟩ hv).1 hw.1
    refine ⟨⟨⟨⟨v',hv'⟩,hv,rfl⟩,?_,hw.1⟩,fun _ hy => hw.2 _ hy.2.2⟩
    apply SimpleGraph.ConnectedComponent.mem_coe_supp_of_adj
      ⟨⟨v',hv'⟩,hv,rfl⟩ ⟨by trivial,hwnu⟩
    simp only [SimpleGraph.Subgraph.induce_verts, SimpleGraph.Subgraph.verts_top,
      Set.mem_sdiff, Set.mem_univ, true_and, SimpleGraph.Subgraph.induce_adj,
      hwnu, not_false_eq_true, and_self, SimpleGraph.Subgraph.top_adj, M.adj_sub hw.1,
      and_true] at hv' ⊢
    trivial
  apply Nat.not_even_iff_odd.2 c.prop
  letI : Fintype ↑(M.induce (Subtype.val '' c.val.supp)).verts := Fintype.ofFinite _
  letI : Fintype c.val.supp := Fintype.ofFinite _
  simpa [Finset.card_image_of_injective] using hMmatch.even_card

/-- The Tutte deficiency of an actual near-perfect matching is at
most one. No perfect-matching existence assumption is introduced. -/
theorem near_tutte_bound (hm : M.IsMatching) {a : V}
    (hverts : M.verts = {v : V | v ≠ a}) (U : Set V) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard + 1 := by
  classical
  choose f hf g hg hfg using near_odd_witness hm hverts (U := U)
  have hno : a ∉ M.verts := by rw [hverts]; simp
  have hinj : Function.Injective f := by
    intro c d he
    have hgEq : g c = g d := by
      apply Subtype.val_injective
      rcases hfg c with ec | ec <;> rcases hfg d with ed | ed
      · exact hm.eq_of_adj_right ec (he.symm ▸ ed)
      · exact False.elim (hno (M.edge_vert (show M.Adj (g c : V) a from (he.trans ed.2) ▸ ec).symm))
      · exact False.elim (hno (M.edge_vert (show M.Adj (g d : V) a from (he.symm.trans ec.2) ▸ ed).symm))
      · exact ec.1.trans ed.1.symm
    exact Subtype.val_injective (SimpleGraph.ConnectedComponent.eq_of_common_vertex (hg c) (hgEq ▸ hg d))
  have hle := Nat.card_le_card_of_injective
    (fun c => (⟨f c,hf c⟩ : (U ∪ {a} : Set V))) (fun c d h => hinj (congrArg Subtype.val h))
  have hle' : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ (U ∪ {a}).ncard := by
    simpa only [Nat.card_coe_set_eq] using hle
  exact hle'.trans (by simpa only [Set.ncard_singleton] using Set.ncard_union_le U ({a} : Set V))

end Main7A2.Collab
#print axioms Main7A2.Collab.near_odd_witness
#print axioms Main7A2.Collab.near_tutte_bound
