import Main7A2.CrossGroupMixedActualMatching

open Finset Main7
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Full-high Hall construction with three genuine candidate edges.
The required expansion is precisely the R92 row hypothesis. -/
theorem full_high_shore_matching {L Q : Finset V}
    (hLQ : Disjoint L Q) (hsize : Q.card=L.card+4)
    {a b c d e f : V}
    (hab : G.Adj a b) (hcd : G.Adj c d) (hef : G.Adj e f)
    (hA : ({a,b}:Finset V)⊆Q) (hB : ({c,d}:Finset V)⊆Q)
    (hC : ({e,f}:Finset V)⊆Q)
    (hAB : Disjoint ({a,b}:Finset V) {c,d})
    (hAC : Disjoint ({a,b}:Finset V) {e,f})
    (hBC : Disjoint ({c,d}:Finset V) {e,f})
    (hmin : ∀ x : ↥L, 3≤(Q.filter (G.Adj x)).card)
    (hlarge : ∀ X : Finset ↥L, 2≤X.card →
      X.card+4≤(X.biUnion (fun x => Q.filter (G.Adj x))).card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=(↑(L∪Q) : Set V) := by
  classical
  let A : Finset V := {a,b}
  let B : Finset V := {c,d}
  let C : Finset V := {e,f}
  have ha : A.card=2 := by simp [A,hab.ne]
  have hb : B.card=2 := by simp [B,hcd.ne]
  have hc : C.card=2 := by simp [C,hef.ne]
  let N (x : ↥L) := Q.filter (G.Adj x)
  obtain ⟨D,hD,g,hg,hmem⟩ := reserved_two_blocks_transversal N A B C
    ha hb hc hAB hAC hBC hmin hlarge
  have hDQ : D⊆Q := by
    rcases hD with h|h|h
    · rw [h]; exact union_subset hA hB
    · rw [h]; exact union_subset hA hC
    · rw [h]; exact union_subset hB hC
  have hcard : D.card=4 := by
    rcases hD with h|h|h
    · rw [h,card_union_of_disjoint hAB,ha,hb]
    · rw [h,card_union_of_disjoint hAC,ha,hc]
    · rw [h,card_union_of_disjoint hBC,hb,hc]
  have hrem : (Q \ D).card=L.card := by
    have hh := card_sdiff_add_card_eq_card hDQ
    omega
  have hreserve : ∃ F : G.Subgraph, F.IsMatching ∧ F.verts=(↑D : Set V) := by
    rcases hD with h|h|h
    · rw [h]; exact two_edge_reserve hab hcd hAB
    · rw [h]; exact two_edge_reserve hab hef hAC
    · rw [h]; exact two_edge_reserve hcd hef hBC
  obtain ⟨F,hF,hFV⟩ := hreserve
  have hgmem (x : ↥L) : g x∈Q \ D ∧ G.Adj x (g x) := by
    obtain ⟨hN,hout⟩ := mem_sdiff.mp (hmem x)
    obtain ⟨hq,hadj⟩ := mem_filter.mp hN
    exact ⟨mem_sdiff.mpr ⟨hq,hout⟩,hadj⟩
  obtain ⟨M,hM,hMV,_⟩ := complete_reserved_matching hLQ hDQ hrem F hF hFV g hg hgmem
  exact ⟨M,hM,hMV⟩
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_high_shore_matching
