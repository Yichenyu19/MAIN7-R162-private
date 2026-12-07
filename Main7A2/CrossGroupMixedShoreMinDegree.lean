import Main7A2.CrossGroupMixedThreeEdges
open Finset
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R92 matching on the two shores, with the three-edge premise discharged. -/
theorem full_high_shore_matching_of_min_degree {L Q : Finset V}
    (hLQ : Disjoint L Q) (hsize : Q.card=L.card+4)
    (hQ : 7≤Q.card)
    (hdeg : ∀ v∈Q, 3≤(Q.filter (G.Adj v)).card)
    (hmin : ∀ x : ↥L, 3≤(Q.filter (G.Adj x)).card)
    (hlarge : ∀ X : Finset ↥L, 2≤X.card →
      X.card+4≤(X.biUnion (fun x => Q.filter (G.Adj x))).card) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts=(↑(L∪Q) : Set V) := by
  obtain ⟨a,b,c,d,e,f,hab,hcd,hef,hA,hB,hC,hAB,hAC,hBC⟩ :=
    three_disjoint_edges Q hQ hdeg
  exact full_high_shore_matching hLQ hsize hab hcd hef hA hB hC hAB hAC hBC hmin hlarge
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_high_shore_matching_of_min_degree
