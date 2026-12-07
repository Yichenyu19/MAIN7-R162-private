import Main7A2.CollabSevenShoreThree
import Main7A2.R68CMinFiveUnconditional
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
variable {V : Type*} {G : SimpleGraph V}

/-- Lift a perfect matching on an actual induced carrier. The lifted
matching has exactly that carrier as its covered vertex set. -/
theorem lift_induced_perfect {S : Set V}
    (N : (G.induce S).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = S := by
  classical
  let f : G.induce S →g G := ⟨Subtype.val,fun e => e⟩
  let M := N.map f
  have hi : Function.Injective f := Subtype.val_injective
  refine ⟨M,hN.1.map f hi,?_⟩
  ext v
  change v ∈ f '' N.verts ↔ v ∈ S
  constructor
  · rintro ⟨w,_,rfl⟩
    exact w.property
  · intro hv
    let w : S := ⟨v,hv⟩
    obtain ⟨u,e,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN w
    exact ⟨w,N.edge_vert e,rfl⟩

/-- Insert a specified actual edge disjoint from the current matching. -/
theorem extend_matching_reserved {M : G.Subgraph} (hM : M.IsMatching)
    {x y : V} (e : G.Adj x y) (hx : x ∉ M.verts) (hy : y ∉ M.verts) :
    ∃ L : G.Subgraph, L.IsMatching ∧ L.Adj x y ∧
      L.verts = M.verts ∪ {x,y} := by
  classical
  let E := G.subgraphOfAdj e
  have hE : E.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj e
  have hdis : Disjoint M.support E.support := by
    apply Set.disjoint_left.mpr
    intro v hv hvE
    obtain ⟨w,ev⟩ := (SimpleGraph.Subgraph.mem_support M).mp hv
    obtain ⟨u,eu⟩ := (SimpleGraph.Subgraph.mem_support E).mp hvE
    have hvM := M.edge_vert ev
    have hvE' := E.edge_vert eu
    change v ∈ (G.subgraphOfAdj e).verts at hvE'
    rw [SimpleGraph.subgraphOfAdj_verts] at hvE'
    rcases Set.mem_insert_iff.mp hvE' with he | he
    · exact hx (he ▸ hvM)
    · exact hy ((Set.mem_singleton_iff.mp he) ▸ hvM)
  refine ⟨M ⊔ E,hM.sup hE hdis,?_,?_⟩
  · apply SimpleGraph.Subgraph.sup_adj.mpr
    right
    change (G.subgraphOfAdj e).Adj x y
    simp
  · change M.verts ∪ E.verts = M.verts ∪ {x,y}
    rw [show E.verts = {x,y} from SimpleGraph.subgraphOfAdj_verts G e]

/-- A perfect matching after deleting the endpoints of a reserved edge
and an exposed vertex extends to an actual near-perfect matching. -/
theorem lift_reserved_near_perfect {x y a : V}
    (e : G.Adj x y) (hxa : x ≠ a) (hya : y ≠ a)
    (N : (G.induce {v : V | v ≠ x ∧ v ≠ y ∧ v ≠ a}).Subgraph)
    (hN : N.IsPerfectMatching) :
    ∃ L : G.Subgraph, L.IsMatching ∧ L.Adj x y ∧
      L.verts = {v : V | v ≠ a} := by
  classical
  obtain ⟨M,hM,hv⟩ := lift_induced_perfect N hN
  have hx : x ∉ M.verts := by rw [hv]; simp
  have hy : y ∉ M.verts := by rw [hv]; simp
  obtain ⟨L,hL,he,hverts⟩ := extend_matching_reserved hM e hx hy
  refine ⟨L,hL,he,?_⟩
  rw [hverts,hv]
  ext v
  simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (h | rfl | rfl)
    · exact h.2.2
    · exact hxa
    · exact hya
  · intro h
    by_cases hx : v=x
    · exact Or.inr (Or.inl hx)
    · by_cases hy : v=y
      · exact Or.inr (Or.inr hy)
      · exact Or.inl ⟨hx,hy,h⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Use the other lane's verified factor-critical theorem to obtain
an actual original-graph matching exposing any specified vertex. -/
theorem small_odd_actual_matching (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) (a : V) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v : V | v ≠ a} := by
  obtain ⟨N,hN⟩ := r68c_min_five_odd_factor_critical hc hS hmin hodd a
  exact lift_induced_perfect N hN

end Main7A2.Collab
#print axioms Main7A2.Collab.lift_induced_perfect
#print axioms Main7A2.Collab.extend_matching_reserved
#print axioms Main7A2.Collab.lift_reserved_near_perfect
#print axioms Main7A2.Collab.small_odd_actual_matching
