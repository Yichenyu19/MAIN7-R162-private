import Main7A2.AuditR109ThreeCommonPrepared
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

/-- A family of local colour permutations gives a proper colouring
precisely when the new labels agree at both ends of each physical edge. -/
def permuteAt {H : SimpleGraph V} {k : Nat} (φ : ProperEdgeColouring H k)
    (π : V → Equiv.Perm (Fin k))
    (h : ∀ u v (e : H.Adj u v), π u (φ.colour e) = π v (φ.colour e)) :
    ProperEdgeColouring H k where
  colour := fun {u _} e => π u (φ.colour e)
  symmetric := fun {u v} e => (h u v e).trans (congrArg (π v) (φ.symmetric e))
  proper := fun e f hn he => φ.proper e f hn ((π _).injective he)

theorem permuteAt_missing {H : SimpleGraph V} {k : Nat} (φ : ProperEdgeColouring H k)
    (π : V → Equiv.Perm (Fin k))
    (h : ∀ u v (e : H.Adj u v), π u (φ.colour e) = π v (φ.colour e))
    (u : V) (c : Fin k) :
    (permuteAt φ π h).Missing u (π u c) ↔ φ.Missing u c := by
  constructor
  · intro hm v e he
    exact hm e (congrArg (π u) he)
  · intro hm v e he
    exact hm e ((π u).injective he)

/-- Reverse any selected rows between two distinct nonadjacent
vertices. The colour permutation transports precisely the selected
labels at the first vertex; its inverse transports the other row.
All unaffected labels must be fixed at the two central vertices. -/
theorem reverse_rows (hc : SevenCritical G)
    (e : G.Adj x s) (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (S : Finset V) (hxS : x ∉ S) (hzS : z ∉ S) (hsS : s ∉ S)
    (f : ∀ w ∈ S, (FanRoot G x s).Adj x w)
    (g : ∀ w ∈ S, (FanRoot G x s).Adj z w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (ρ : Equiv.Perm (Fin 7))
    (hrow : ∀ w (hw : w ∈ S), ρ (φ.colour (f w hw)) = φ.colour (g w hw))
    (hfixX : ∀ w (h : (FanRoot G x s).Adj x w), w ∉ S →
      ρ (φ.colour h) = φ.colour h)
    (hfixZ : ∀ w (h : (FanRoot G x s).Adj z w), w ∉ S →
      ρ.symm (φ.colour h) = φ.colour h)
    {a m : Fin 7} (hm : φ.Missing x m) (ha : φ.Missing s a) (hρ : ρ m = a) :
    False := by
  classical
  let π : V → Equiv.Perm (Fin 7) := fun v =>
    if v = x then ρ else if v = z then ρ.symm else
      if hv : v ∈ S then Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv))
      else Equiv.refl _
  have πx : π x = ρ := by simp [π]
  have πz : π z = ρ.symm := by simp [π,hzx]
  have πrow (v : V) (hv : v ∈ S) :
      π v = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) := by
    have h1 : v ≠ x := fun he => hxS (he ▸ hv)
    have h2 : v ≠ z := fun he => hzS (he ▸ hv)
    simp [π,h1,h2,hv]
  have πout (v : V) (hvx : v ≠ x) (hvz : v ≠ z) (hv : v ∉ S) :
      π v = Equiv.refl _ := by simp [π,hvx,hvz,hv]
  have πs : π s = Equiv.refl _ := πout s e.ne.symm hzs.symm hsS
  have outside (u v : V) (h : (FanRoot G x s).Adj u v)
      (hux : u ≠ x) (huz : u ≠ z) (hvx : v ≠ x) (hvz : v ≠ z) :
      π u (φ.colour h) = φ.colour h := by
    by_cases hu : u ∈ S
    · rw [πrow u hu]
      have h1 : φ.colour h ≠ φ.colour (f u hu) := by
        rw [φ.symmetric (f u hu)]
        exact φ.proper h (f u hu).symm hvx
      have h2 : φ.colour h ≠ φ.colour (g u hu) := by
        rw [φ.symmetric (g u hu)]
        exact φ.proper h (g u hu).symm hvz
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    · rw [πout u hux huz hu]
      rfl
  have rootX (v : V) (h : (FanRoot G x s).Adj x v) :
      π x (φ.colour h) = π v (φ.colour h) := by
    rw [πx]
    have hvx := h.ne.symm
    have hvz : v ≠ z := fun he => hn (he ▸ (fanRoot_adj_iff.mp h).1)
    by_cases hv : v ∈ S
    · rw [πrow v hv]
      change ρ (φ.colour (f v hv)) = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) (φ.colour (f v hv))
      rw [Equiv.swap_apply_left]
      exact hrow v hv
    · rw [πout v hvx hvz hv]
      exact hfixX v h hv
  have rootZ (v : V) (h : (FanRoot G x s).Adj z v) :
      π z (φ.colour h) = π v (φ.colour h) := by
    rw [πz]
    have hvz := h.ne.symm
    have hvx : v ≠ x := fun he => hn (he ▸ (fanRoot_adj_iff.mp h).1.symm)
    by_cases hv : v ∈ S
    · rw [πrow v hv]
      change ρ.symm (φ.colour (g v hv)) = Equiv.swap (φ.colour (f v hv)) (φ.colour (g v hv)) (φ.colour (g v hv))
      rw [Equiv.swap_apply_right,← hrow v hv,Equiv.symm_apply_apply]
    · rw [πout v hvx hvz hv]
      exact hfixZ v h hv
  have compat (u v : V) (h : (FanRoot G x s).Adj u v) :
      π u (φ.colour h) = π v (φ.colour h) := by
    by_cases hux : u = x
    · subst u; exact rootX v h
    by_cases huz : u = z
    · subst u; exact rootZ v h
    by_cases hvx : v = x
    · subst v; rw [φ.symmetric h]; exact (rootX u h.symm).symm
    by_cases hvz : v = z
    · subst v; rw [φ.symmetric h]; exact (rootZ u h.symm).symm
    have h1 := outside u v h hux huz hvx hvz
    have h2 := outside v u h.symm hvx hvz hux huz
    rw [← φ.symmetric h] at h2
    exact h1.trans h2.symm
  let ψ := permuteAt φ π compat
  have hx : ψ.Missing x a := by
    have h := (permuteAt_missing φ π compat x m).2 hm
    rw [πx,hρ] at h
    exact h
  have hs : ψ.Missing s a := by
    have h := (permuteAt_missing φ π compat s a).2 ha
    rw [πs] at h
    exact h
  exact hc.no_seven_colour ⟨ψ.restoreEdge a hx hs⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.permuteAt_missing
#print axioms Main7A2.AuditSpecial.ProtectedRouting.reverse_rows
