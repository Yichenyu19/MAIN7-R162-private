import Main7A2.AuditRemoteLowArm

open Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditTight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A complete component exchange separated from the root missing m
preserves the shared root colour gamma. -/
private theorem keep_gamma {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (m γ : Fin 7) (z v : V)
    (hp : ¬ φ.Missing v γ)
    (hs : φ.Missing v m → ¬ (φ.twoColour m γ).Reachable z v) :
    ¬ (φ.kempeSwap m γ z).Missing v γ := by
  intro h
  by_cases hr : (φ.twoColour m γ).Reachable z v
  · have hm := (φ.missing_kempeSwap m γ γ z v hr).1 h
    exact hs (by simpa only [Equiv.swap_apply_right] using hm) hr
  · exact hp ((φ.missing_kempeSwap_of_not_reachable m γ γ z v hr).1 h)

/-- Actual remote low arm with a non-gamma stem must link every missing
root colour other than the stem colour to its physical missing root. -/
theorem remote_low_arm_link (hc : SevenCritical G) {x y w z r : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y w) (heγ : φ.colour e ≠ γ)
    (hem : φ.colour e ≠ m)
    (f : (FanRoot G x y).Adj z w) (hzm : φ.Missing z m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  have hf := remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy e heγ f
  have hmg : m ≠ γ := by
    intro h
    subst m
    exact hzm f hf
  by_contra hnot
  have hsep (v : V) (hv : v = x ∨ v = y) (hmv : φ.Missing v m) :
      ¬ (φ.twoColour m γ).Reachable z v := by
    have heq : v = r := by
      rcases hv with hv | hv <;> rcases hr with hr | hr
      · exact hv.trans hr.symm
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hm hmv⟩)
      · exact hv.trans hr.symm
    simpa only [heq] using hnot
  let ψ := φ.kempeSwap m γ z
  have hx' : ¬ ψ.Missing x γ := keep_gamma φ m γ z x hpx (hsep x (.inl rfl))
  have hy' : ¬ ψ.Missing y γ := keep_gamma φ m γ z y hpy (hsep y (.inr rfl))
  have he' : ψ.colour e = φ.colour e := by
    by_cases h : (φ.twoColour m γ).Reachable z y
    · rw [φ.kempeSwap_colour_of_reachable m γ e h]
      exact Equiv.swap_apply_of_ne_of_ne hem heγ
    · exact φ.kempeSwap_colour_of_not_reachable m γ e h
  have hf' : ψ.colour f = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ f SimpleGraph.Reachable.rfl,hf,Equiv.swap_apply_right]
  have hlock := remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz ψ γ hx' hy' e (he'.trans_ne heγ) f
  exact hmg (hf'.symm.trans hlock)

end Main7A2.AuditTight

#print axioms Main7A2.AuditTight.remote_low_arm_link
