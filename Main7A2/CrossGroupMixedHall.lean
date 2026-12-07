import Main7A2.CrossGroupMixedMatchingChoice
import Mathlib.Combinatorics.Hall.Finite
open Finset
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The chosen two blocks leave a genuine injective transversal of the
low-neighbour rows. Uses the finite Mathlib Hall theorem, not the
project's weighted Hall layer. -/
theorem reserved_two_blocks_transversal (N : W → Finset V)
    (A B C : Finset V)
    (hA : A.card=2) (hB : B.card=2) (hC : C.card=2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hmin : ∀ a, 3≤(N a).card)
    (hlarge : ∀ X : Finset W, 2≤X.card → X.card+4≤(X.biUnion N).card) :
    ∃ D : Finset V, (D=A∪B ∨ D=A∪C ∨ D=B∪C) ∧
      ∃ f : W → V, Function.Injective f ∧ ∀ a, f a∈N a \ D := by
  classical
  have htriple (a b c : W) (hab' : a≠b) (hac' : a≠c) (hbc' : b≠c) :
      7≤(N a∪N b∪N c).card := by
    let X : Finset W := {a,b,c}
    have hX : X.card=3 := by
      simp [X,card_insert_of_notMem,hab',hac',hbc']
    have h := hlarge X (by omega)
    have he : X.biUnion N=N a∪N b∪N c := by
      ext v
      simp [X,mem_biUnion,or_assoc]
    rw [he,hX] at h
    exact h
  have hchoice := two_blocks_leave_neighbours (univ : Finset W) N
    A B C hA hB hC hab hac hbc
    (fun a _ => hmin a) (fun a _ b _ c _ => htriple a b c)
  have hex : ∃ D : Finset V, (D=A∪B ∨ D=A∪C ∨ D=B∪C) ∧
      ∀ a, ¬ N a⊆D := by
    rcases hchoice with h|h|h
    · exact ⟨B∪C,Or.inr (Or.inr rfl),fun a => h a (mem_univ _)⟩
    · exact ⟨A∪C,Or.inr (Or.inl rfl),fun a => h a (mem_univ _)⟩
    · exact ⟨A∪B,Or.inl rfl,fun a => h a (mem_univ _)⟩
  obtain ⟨D,hD,hleave⟩ := hex
  refine ⟨D,hD,?_⟩
  have hdcard : D.card≤4 := by
    rcases hD with h|h|h
    · rw [h]; simpa [hA,hB] using card_union_le A B
    · rw [h]; simpa [hA,hC] using card_union_le A C
    · rw [h]; simpa [hB,hC] using card_union_le B C
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun a => N a \ D)).mp
  intro X
  by_cases hX : 2≤X.card
  · have h := hlarge X hX
    have hsub : X.biUnion N⊆(X.biUnion (fun a => N a \ D))∪D := by
      intro v hv
      obtain ⟨a,ha,hvN⟩ := mem_biUnion.mp hv
      by_cases hvD : v∈D
      · exact mem_union_right _ hvD
      · exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hvN,hvD⟩⟩)
    have hup := (card_le_card hsub).trans (card_union_le _ _)
    omega
  · by_cases h0 : X.card=0
    · omega
    have h1 : X.card=1 := by omega
    obtain ⟨a,ha⟩ := card_eq_one.mp h1
    obtain ⟨v,hv,hvD⟩ := not_subset.mp (hleave a)
    rw [ha,singleton_biUnion,card_singleton]
    exact card_pos.mpr ⟨v,mem_sdiff.mpr ⟨hv,hvD⟩⟩
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.reserved_two_blocks_transversal
