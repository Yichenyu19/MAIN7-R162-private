import Main7A2.CollabOddHost
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} {J : SimpleGraph V}

/-- Add one reserve vertex, adjacent to precisely the permitted
exposed vertices. The original edges are unchanged. -/
def reserveAugment (J : SimpleGraph V) (A : Set V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | some v, some w => J.Adj v w
    | none, some w => w ∈ A
    | some v, none => v ∈ A
    | none, none => False
  symm := by
    constructor
    intro x y h
    cases x <;> cases y <;> exact (by first | exact h | exact h.symm)
  loopless := by
    constructor
    intro x h
    cases x with
    | none => exact h
    | some v => exact J.irrefl h

/-- A perfect matching in the augmented graph yields a genuine
near-perfect matching of the unaugmented graph with exposure in A. -/
theorem reserve_augment_extract {A : Set V}
    (N : (reserveAugment J A).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ a ∈ A, ∃ M : J.Subgraph, M.IsMatching ∧ M.verts = {v : V | v ≠ a} := by
  classical
  obtain ⟨w,ew,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN none
  cases w with
  | none => exact False.elim (N.adj_sub ew)
  | some a =>
    have ha : a ∈ A := N.adj_sub ew
    have havoid {v u : V} (e : N.Adj (some v) (some u)) : v ≠ a := by
      intro he
      subst v
      have h := hN.1.eq_of_adj_left ew.symm e
      cases h
    let M : J.Subgraph :=
      { verts := {v : V | v ≠ a}
        Adj := fun v u => N.Adj (some v) (some u)
        adj_sub := fun e => N.adj_sub e
        edge_vert := fun e => havoid e
        symm := ⟨fun _ _ e => e.symm⟩ }
    refine ⟨a,ha,M,?_,rfl⟩
    intro v hv
    obtain ⟨u,eu,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hN (some v)
    cases u with
    | none =>
      have he := hN.1.eq_of_adj_left eu.symm ew
      exact False.elim (hv (Option.some.inj he))
    | some b =>
      refine ⟨b,eu,?_⟩
      intro c ec
      exact Option.some.inj (hN.1.eq_of_adj_left ec eu)

/-- Conversely, a real near-perfect matching can be completed
with the reserve edge. This makes the reduction an equivalence. -/
theorem reserve_augment_complete {A : Set V} {a : V}
    (ha : a ∈ A) (M : J.Subgraph) (hM : M.IsMatching)
    (hv : M.verts = {v : V | v ≠ a}) :
    ∃ N : (reserveAugment J A).Subgraph, N.IsPerfectMatching := by
  classical
  let f : J →g reserveAugment J A := ⟨some,fun e => e⟩
  let L := M.map f
  have hm := hM.map f (Option.some_injective V)
  have hnone : none ∉ L.verts := by
    rintro ⟨w,_,he⟩
    cases he
  have hsome : some a ∉ L.verts := by
    rintro ⟨w,hw,he⟩
    have he' : w = a := Option.some.inj he
    have hw' : w ∈ {v : V | v ≠ a} := hv ▸ hw
    exact hw' he'
  have e : (reserveAugment J A).Adj none (some a) := ha
  obtain ⟨N,hN,_,hverts⟩ := extend_matching_reserved hm e hnone hsome
  refine ⟨N,SimpleGraph.Subgraph.isPerfectMatching_iff.mpr ?_⟩
  intro v
  apply hN
  rw [hverts]
  cases v with
  | none => exact Or.inr (by simp)
  | some b =>
    by_cases hb : b=a
    · exact Or.inr (by simp [hb])
    · exact Or.inl ⟨b,hv.symm ▸ hb,rfl⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.reserve_augment_extract
#print axioms Main7A2.Collab.reserve_augment_complete
