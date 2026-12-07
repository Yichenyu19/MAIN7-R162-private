import Main7A2.CollabNearTutte
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
variable {V : Type*} {G : SimpleGraph V}

/-- Deleting any vertex of a graph with a perfect matching leaves
a matching exposing exactly its previous partner. -/
theorem perfect_delete_one_near (N : G.Subgraph) (hN : N.IsPerfectMatching) (x : V) :
    ∃ a : {v : V // v ≠ x}, ∃ M : (G.induce {v : V | v ≠ x}).Subgraph,
      M.IsMatching ∧ M.verts = {v | v ≠ a} := by
  classical
  obtain ⟨a,ea,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN x
  have hax : a ≠ x := (N.adj_sub ea).ne.symm
  let b : {v : V // v ≠ x} := ⟨a,hax⟩
  let M : (G.induce {v : V | v ≠ x}).Subgraph :=
    { verts := {v | v ≠ b}
      Adj := fun v w => N.Adj v w
      adj_sub := fun e => N.adj_sub e
      edge_vert := by
        intro v w e h
        have hv : (v : V) = a := congrArg Subtype.val h
        have he : N.Adj a w := hv ▸ e
        exact w.property (hN.1.eq_of_adj_left he ea.symm)
      symm := ⟨fun _ _ e => e.symm⟩ }
  refine ⟨b,M,?_,rfl⟩
  intro v hv
  obtain ⟨w,ew,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN (v : V)
  have hw : w ≠ x := by
    intro he
    subst w
    exact hv (Subtype.ext (hN.1.eq_of_adj_left ew.symm ea))
  refine ⟨⟨w,hw⟩,ew,?_⟩
  intro z ez
  exact Subtype.ext (hN.1.eq_of_adj_left ez ew)

/-- Factor-criticality at q supplies the actual near-perfect
matching on the manuscript's J = G minus q,q'. -/
theorem double_delete_near {q q' : V} (hne : q' ≠ q)
    (N : (G.induce {v : V | v ≠ q}).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ a : {v : V // v ≠ q ∧ v ≠ q'},
      ∃ M : (G.induce {v : V | v ≠ q ∧ v ≠ q'}).Subgraph,
      M.IsMatching ∧ M.verts = {v | v ≠ a} := by
  classical
  let U := {v : V | v ≠ q}
  let x : U := ⟨q',hne⟩
  obtain ⟨a,M,hm,hverts⟩ := perfect_delete_one_near N hN x
  let W := {v : V | v ≠ q ∧ v ≠ q'}
  let f : (G.induce U).induce {v : U | v ≠ x} →g G.induce W :=
    ⟨fun v => ⟨v.val.val,v.val.property,fun h => v.property (Subtype.ext h)⟩,fun e => e⟩
  have hf : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun t : W => t.val) h
  let L := M.map f
  refine ⟨f a,L,hm.map f hf,?_⟩
  ext v
  change v ∈ f '' M.verts ↔ v ≠ f a
  constructor
  · rintro ⟨w,hw,rfl⟩ h
    have hw' : w ∈ {u | u ≠ a} := hverts ▸ hw
    exact hw' (hf h)
  · intro hv
    let w : {v : U // v ≠ x} :=
      ⟨⟨v.val,v.property.1⟩,fun h => v.property.2 (congrArg Subtype.val h)⟩
    have hw : f w = v := Subtype.ext rfl
    refine ⟨w,?_,hw⟩
    rw [hverts]
    intro he
    exact hv (hw.symm.trans (congrArg f he))

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- Actual near-perfect matching after deleting arbitrary two distinct
vertices of the odd minimum-five critical graph. -/
theorem odd_double_delete_near (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) {q q' : V} (hne : q' ≠ q) :
    ∃ a : {v : V // v ≠ q ∧ v ≠ q'},
      ∃ M : (G.induce {v : V | v ≠ q ∧ v ≠ q'}).Subgraph,
      M.IsMatching ∧ M.verts = {v | v ≠ a} := by
  obtain ⟨N,hN⟩ := r68c_min_five_odd_factor_critical hc hS hmin hodd q
  exact double_delete_near hne N hN

end Main7A2.Collab
#print axioms Main7A2.Collab.perfect_delete_one_near
#print axioms Main7A2.Collab.double_delete_near
#print axioms Main7A2.Collab.odd_double_delete_near
