import Mathlib.Data.Finset.Card
open Finset
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

private theorem common_block_subset {X A B C : Finset V}
    (hab : Disjoint A B) (h1 : X⊆A∪C) (h2 : X⊆B∪C) : X⊆C := by
  intro v hv
  rcases mem_union.mp (h1 hv) with ha|hc
  · rcases mem_union.mp (h2 hv) with hb|hc
    · exact False.elim (disjoint_left.mp hab ha hb)
    · exact hc
  · exact hc

/-- R92: among three disjoint two-vertex blocks, two can be
reserved without covering any low owner's entire neighbourhood.
Only triple expansion and the singleton lower bound are needed. -/
theorem two_blocks_leave_neighbours (L : Finset W) (N : W → Finset V)
    (A B C : Finset V)
    (hA : A.card=2) (hB : B.card=2) (hC : C.card=2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hmin : ∀ a∈L, 3≤(N a).card)
    (htriple : ∀ a∈L, ∀ b∈L, ∀ c∈L, a≠b → a≠c → b≠c →
      7≤(N a∪N b∪N c).card) :
    (∀ a∈L, ¬ N a⊆B∪C) ∨
    (∀ a∈L, ¬ N a⊆A∪C) ∨
    (∀ a∈L, ¬ N a⊆A∪B) := by
  classical
  by_cases h0 : ∀ a∈L, ¬ N a⊆B∪C
  · exact Or.inl h0
  by_cases h1 : ∀ a∈L, ¬ N a⊆A∪C
  · exact Or.inr (Or.inl h1)
  by_cases h2 : ∀ a∈L, ¬ N a⊆A∪B
  · exact Or.inr (Or.inr h2)
  have fail (S : Finset V) (h : ¬ ∀ a∈L, ¬ N a⊆S) :
      ∃ a∈L, N a⊆S := by
    obtain ⟨a,ha⟩ := not_forall.mp h
    have ha' := not_imp.mp ha
    exact ⟨a,ha'.1,not_not.mp ha'.2⟩
  obtain ⟨a,ha,haN⟩ := fail _ h0
  obtain ⟨b,hb,hbN⟩ := fail _ h1
  obtain ⟨c,hc,hcN⟩ := fail _ h2
  have small (x : W) (hx : x∈L) (D : Finset V) (hD : D.card=2)
      (hs : N x⊆D) : False := by
    have h := (hmin x hx).trans (card_le_card hs)
    rw [hD] at h
    exact (by decide : ¬ 3≤2) h
  have hab' : a≠b := by
    intro e
    subst b
    exact small a ha C hC (common_block_subset hab.symm haN hbN)
  have hac' : a≠c := by
    intro e
    subst c
    have hleft : N a⊆C∪B := by rw [union_comm]; exact haN
    exact small a ha B hB (common_block_subset hac.symm hleft hcN)
  have hbc' : b≠c := by
    intro e
    subst c
    have hleft : N b⊆C∪A := by rw [union_comm]; exact hbN
    have hright : N b⊆B∪A := by rw [union_comm]; exact hcN
    exact small b hb A hA (common_block_subset hbc.symm hleft hright)
  have hsub : N a∪N b∪N c⊆A∪B∪C := by
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_union.mp hv with hv|hv
      · rcases mem_union.mp (haN hv) with h|h
        · exact mem_union_left _ (mem_union_right _ h)
        · exact mem_union_right _ h
      · rcases mem_union.mp (hbN hv) with h|h
        · exact mem_union_left _ (mem_union_left _ h)
        · exact mem_union_right _ h
    · exact mem_union_left _ (hcN hv)
  have hup : (A∪B∪C).card≤6 := calc
    _ ≤ (A∪B).card+C.card := card_union_le _ _
    _ ≤ A.card+B.card+C.card := Nat.add_le_add_right (card_union_le _ _) _
    _ = 6 := by rw [hA,hB,hC]
  exact False.elim ((by decide : ¬ 7≤6)
    ((htriple a ha b hb c hc hab' hac' hbc').trans ((card_le_card hsub).trans hup)))
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.two_blocks_leave_neighbours
