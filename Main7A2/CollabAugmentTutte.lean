import Main7A2.CollabDoubleDeleteNear
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
variable {V : Type*} [Finite V] {G : SimpleGraph V} {M : G.Subgraph}

/-- General matching deficiency witness: an odd component must
contain an uncovered vertex or be matched to the deleted set. -/
theorem matching_odd_witness (hm : M.IsMatching) {U : Set V}
    (c : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents) :
    ∃ w ∈ U ∪ M.vertsᶜ, ∃ v : ((⊤ : G.Subgraph).deleteVerts U).verts,
      v ∈ c.val.supp ∧ (M.Adj v w ∨ ((v : V) = w ∧ w ∉ M.verts)) := by
  classical
  by_contra! h
  have hMmatch : (M.induce (Subtype.val '' c.val.supp)).IsMatching := by
    intro v hv
    obtain ⟨⟨v',hv'⟩,⟨hv,rfl⟩⟩ := hv
    have hvM : v' ∈ M.verts := by
      by_contra hn
      exact hn ((h v' (Or.inr hn) ⟨v',hv'⟩ hv).2 rfl)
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

/-- Exact union bound, accounting for uncovered vertices already
inside the deleted set only once. -/
theorem matching_tutte_union_bound (hm : M.IsMatching) (U : Set V) :
    ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ (U ∪ M.vertsᶜ).ncard := by
  classical
  choose f hf g hg hfg using matching_odd_witness hm (U := U)
  have hinj : Function.Injective f := by
    intro c d he
    have hgEq : g c = g d := by
      apply Subtype.val_injective
      rcases hfg c with ec | ec <;> rcases hfg d with ed | ed
      · exact hm.eq_of_adj_right ec (he.symm ▸ ed)
      · exact False.elim (ed.2 (he ▸ M.edge_vert ec.symm))
      · exact False.elim (ec.2 (he.symm ▸ M.edge_vert ed.symm))
      · exact ec.1.trans (he.trans ed.1.symm)
    exact Subtype.val_injective (SimpleGraph.ConnectedComponent.eq_of_common_vertex (hg c) (hgEq ▸ hg d))
  have hle := Nat.card_le_card_of_injective
    (fun c => (⟨f c,hf c⟩ : (U ∪ M.vertsᶜ : Set V))) (fun c d h => hinj (congrArg Subtype.val h))
  simpa only [Nat.card_coe_set_eq] using hle

/-- Lift a near-perfect matching to the augmented graph without
adding an edge. Exactly two vertices are uncovered. -/
theorem augment_two_exposed {A : Set V} {a : V}
    (hm : M.IsMatching) (hv : M.verts = {v | v ≠ a}) :
    ∃ N : (reserveAugment G A).Subgraph, N.IsMatching ∧
      N.vertsᶜ = ({none,some a} : Set (Option V)) := by
  classical
  let f : G →g reserveAugment G A := ⟨some,fun e => e⟩
  let N := M.map f
  refine ⟨N,hm.map f (Option.some_injective V),?_⟩
  ext v
  change v ∉ f '' M.verts ↔ _
  cases v with
  | none =>
    constructor
    · intro _
      simp
    · intro _ h
      obtain ⟨w,_,he⟩ := h
      cases he
  | some b =>
    have hh : some b ∈ f '' M.verts ↔ b ≠ a := by
      constructor
      · rintro ⟨w,hw,he⟩
        have he' : w = b := Option.some.inj he
        subst w
        rw [hv] at hw
        exact hw
      · intro hb
        exact ⟨b,by rw [hv]; exact hb,rfl⟩
    rw [hh]
    simp

/-- If the new reserve vertex is in the removed set, an existing
near-perfect matching allows at most one additional odd component. -/
theorem augment_deleted_reserve_bound {A : Set V} {a : V}
    (hm : M.IsMatching) (hv : M.verts = {v | v ≠ a})
    (U : Set (Option V)) (hU : none ∈ U) :
    ((⊤ : (reserveAugment G A).Subgraph).deleteVerts U).coe.oddComponents.ncard ≤ U.ncard+1 := by
  obtain ⟨N,hN,hverts⟩ := augment_two_exposed (A := A) hm hv
  have h := matching_tutte_union_bound hN U
  rw [hverts] at h
  have he : U ∪ ({none,some a} : Set (Option V)) = U ∪ {some a} := by
    ext v
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
    aesop
  rw [he] at h
  exact h.trans (by simpa only [Set.ncard_singleton] using Set.ncard_union_le U ({some a} : Set (Option V)))

end Main7A2.Collab
#print axioms Main7A2.Collab.matching_tutte_union_bound
#print axioms Main7A2.Collab.augment_two_exposed
#print axioms Main7A2.Collab.augment_deleted_reserve_bound
