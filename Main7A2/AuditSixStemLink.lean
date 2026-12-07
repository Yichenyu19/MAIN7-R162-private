import Main7A2.AuditTightProjection

open Finset
open Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditTight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A separated exchange preserves the shared present colour at a root
unless the root is both missing the other colour and reached. -/
private theorem swap_gamma_present {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (m γ : Fin 7) (s v : V)
    (hγ : ¬ φ.Missing v γ)
    (hsep : φ.Missing v m → ¬ (φ.twoColour m γ).Reachable s v) :
    ¬ (φ.kempeSwap m γ s).Missing v γ := by
  intro hm
  by_cases h : (φ.twoColour m γ).Reachable s v
  · have h' := (φ.missing_kempeSwap m γ γ s v h).1 hm
    exact hsep (by simpa only [Equiv.swap_apply_right] using h') h
  · exact hγ ((φ.missing_kempeSwap_of_not_reachable m γ γ s v h).1 hm)

/-- The six-stem locking assertion in the receiver argument.
The link is forced in the same actual root table, not in another colouring. -/
theorem six_stem_link (hc : SevenCritical G) {x y s r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s) (heγ : φ.colour e ≠ γ)
    (hem : φ.colour e ≠ m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable s r := by
  classical
  have hsg := six_stem_missing hc hxy hx hy hs φ γ hpx hpy e heγ
  have hmg : m ≠ γ := by
    intro h
    subst m
    rcases hr with h | h
    · exact hpx (h ▸ hm)
    · exact hpy (h ▸ hm)
  have hsx : s ≠ x := by intro h; subst s; omega
  have hsy : s ≠ y := e.ne.symm
  have hsm : ¬ φ.Missing s m := by
    intro h
    have hcount := φ.degree_add_fanMissing hxy s
    simp only [hs, hsx, hsy, or_self, ite_false, Nat.add_zero] at hcount
    have hcard : (φ.retainedMissing univ s).card = 1 := by omega
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,h]
      · simp [retainedMissing,hsg]
    have hh := Finset.card_le_card hsub
    simp [hmg,hcard] at hh
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable s v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ s
  have hx' : ¬ ψ.Missing x γ := swap_gamma_present φ m γ s x hpx
    (hsep x (.inl rfl))
  have hy' : ¬ ψ.Missing y γ := swap_gamma_present φ m γ s y hpy
    (hsep y (.inr rfl))
  have he' : ψ.colour e = φ.colour e := by
    by_cases h : (φ.twoColour m γ).Reachable s y
    · rw [φ.kempeSwap_colour_of_reachable m γ e h]
      exact Equiv.swap_apply_of_ne_of_ne hem heγ
    · exact φ.kempeSwap_colour_of_not_reachable m γ e h
  have hmissing := six_stem_missing hc hxy hx hy hs ψ γ hx' hy' e (he'.trans_ne heγ)
  have hsm' := (φ.missing_kempeSwap m γ γ s s SimpleGraph.Reachable.rfl).1 hmissing
  exact hsm (by simpa only [Equiv.swap_apply_right] using hsm')

end Main7A2.AuditTight

#print axioms Main7A2.AuditTight.six_stem_link
