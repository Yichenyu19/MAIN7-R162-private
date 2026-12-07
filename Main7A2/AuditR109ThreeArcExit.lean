import Main7A2.AuditR109ProtectedToken
open Finset
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {C : Type*} [DecidableEq C]
set_option maxHeartbeats 5000000

/-- At most two internal colour positions can absorb arrows.
With three injective tails and heads there is a short exit path
from the complement of the two-colour set to its complement. -/
def ShortExit (a b : Fin 3 → C) (R : Finset C) : Prop :=
  (∃ i, a i ∉ R ∧ b i ∉ R) ∨
  (∃ i j, a i ∉ R ∧ b i ∈ R ∧ b i = a j ∧ b j ∉ R) ∨
  (∃ i j k, a i ∉ R ∧ b i ∈ R ∧ b i = a j ∧
      b j ∈ R ∧ b j = a k ∧ b k ∉ R)

theorem three_arrows_exit (a b : Fin 3 → C) (R : Finset C)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hR : R.card = 2) : ShortExit a b R := by
  classical
  obtain ⟨r,t,hrt,he⟩ := card_eq_two.mp hR
  subst R
  by_contra hn
  have h1 (i : Fin 3) (hi : a i ∉ ({r,t}:Finset C)) : b i ∈ ({r,t}:Finset C) := by
    by_contra h
    exact hn (.inl ⟨i,hi,h⟩)
  have h2 (i j : Fin 3) (hi : a i ∉ ({r,t}:Finset C))
      (hbi : b i ∈ ({r,t}:Finset C)) (hij : b i = a j) : b j ∈ ({r,t}:Finset C) := by
    by_contra h
    exact hn (.inr (.inl ⟨i,j,hi,hbi,hij,h⟩))
  have h3 (i j k : Fin 3) (hi : a i ∉ ({r,t}:Finset C))
      (hbi : b i ∈ ({r,t}:Finset C)) (hij : b i = a j)
      (hbj : b j ∈ ({r,t}:Finset C)) (hjk : b j = a k) : b k ∈ ({r,t}:Finset C) := by
    by_contra h
    exact hn (.inr (.inr ⟨i,j,k,hi,hbi,hij,hbj,hjk,h⟩))
  have ha01 : a 0 ≠ a 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (ha h)
  have hb01 : b 0 ≠ b 1 := fun h => (by decide : (0:Fin 3) ≠ 1) (hb h)
  have ha02 : a 0 ≠ a 2 := fun h => (by decide : (0:Fin 3) ≠ 2) (ha h)
  have hb02 : b 0 ≠ b 2 := fun h => (by decide : (0:Fin 3) ≠ 2) (hb h)
  have ha12 : a 1 ≠ a 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (ha h)
  have hb12 : b 1 ≠ b 2 := fun h => (by decide : (1:Fin 3) ≠ 2) (hb h)
  have h10 := h1 0
  have h201 := h2 0 1
  have h3012 := h3 0 1 2
  have h202 := h2 0 2
  have h3021 := h3 0 2 1
  have h11 := h1 1
  have h210 := h2 1 0
  have h3102 := h3 1 0 2
  have h212 := h2 1 2
  have h3120 := h3 1 2 0
  have h12 := h1 2
  have h220 := h2 2 0
  have h3201 := h3 2 0 1
  have h221 := h2 2 1
  have h3210 := h3 2 1 0
  simp only [mem_insert,mem_singleton] at h10 h201 h3012 h202 h3021 h11 h210 h3102 h212 h3120 h12 h220 h3201 h221 h3210
  grind (splits := 60)

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.three_arrows_exit
