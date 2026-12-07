import Main7A2.CollabReserveAugment
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} {G : SimpleGraph V}

/-- On deleting the two endpoints of an actual edge, an augmented
perfect matching produces a near-perfect matching of the original
graph containing that edge and exposing a permitted vertex. -/
theorem reserve_actual_from_augment {x y : V} (e : G.Adj x y)
    (A : Set V)
    (N : (reserveAugment (G.induce {v : V | v ≠ x ∧ v ≠ y})
      {v | (v : V) ∈ A}).Subgraph) (hN : N.IsPerfectMatching) :
    ∃ a ∈ A, ∃ L : G.Subgraph, L.IsMatching ∧ L.Adj x y ∧
      L.verts = {v : V | v ≠ a} := by
  classical
  let S : Set V := {v | v ≠ x ∧ v ≠ y}
  obtain ⟨a,ha,M,hm,hverts⟩ := reserve_augment_extract N hN
  let f : G.induce S →g G := ⟨Subtype.val,fun e => e⟩
  let K := M.map f
  have hi : Function.Injective f := Subtype.val_injective
  have hk : K.IsMatching := hm.map f hi
  have hK : K.verts = {v : V | v ≠ x ∧ v ≠ y ∧ v ≠ (a : V)} := by
    ext v
    change v ∈ f '' M.verts ↔ _
    constructor
    · rintro ⟨w,hw,rfl⟩
      have hw' : w ∈ {u | u ≠ a} := hverts ▸ hw
      exact ⟨w.property.1,w.property.2,fun h => hw' (Subtype.ext h)⟩
    · rintro ⟨hx,hy,hna⟩
      let w : S := ⟨v,hx,hy⟩
      have hw : w ≠ a := fun h => hna (congrArg Subtype.val h)
      exact ⟨w,by rw [hverts]; exact hw,rfl⟩
  have hx : x ∉ K.verts := by rw [hK]; simp
  have hy : y ∉ K.verts := by rw [hK]; simp
  obtain ⟨L,hl,he,hL⟩ := extend_matching_reserved hk e hx hy
  refine ⟨a,ha,L,hl,he,?_⟩
  rw [hL,hK]
  ext v
  simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro (h | rfl | rfl)
    · exact h.2.2
    · exact a.property.1.symm
    · exact a.property.2.symm
  · intro hv
    by_cases hx : v=x
    · exact Or.inr (Or.inl hx)
    · by_cases hy : v=y
      · exact Or.inr (Or.inr hy)
      · exact Or.inl ⟨hx,hy,hv⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.reserve_actual_from_augment
