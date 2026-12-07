import Main7A2.R36COwnerMigration

open Main7 Main7.ProperEdgeColouring Finset Main7A2.AuditReceiver Main7A2.AuditSpecial
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r36c_missing_iff_swap_other {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (a b c : Fin 7) (r v : V)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (φ.kempeSwap a b r).Missing v c ↔ φ.Missing v c := by
  by_cases h : (φ.twoColour a b).Reachable r v
  · rw [φ.missing_kempeSwap a b c r v h, Equiv.swap_apply_of_ne_of_ne hca hcb]
  · exact φ.missing_kempeSwap_of_not_reachable a b c r v h

theorem r36c_colour_swap_other {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) (a b : Fin 7) (r : V)
    {v w : V} (e : P.Adj v w) (ha : φ.colour e ≠ a) (hb : φ.colour e ≠ b) :
    (φ.kempeSwap a b r).colour e = φ.colour e := by
  by_cases h : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b e h, Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b e h

theorem r36c_owner_retained_low_link (hc : SevenCritical G)
    {x y u t : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hu : G.degree u = 7)
    (ht : G.degree t ≤ 5) (htx : t ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ m : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj x u) (hmy : φ.Missing y (φ.colour e))
    (he : φ.colour e ≠ γ) (hem : φ.colour e ≠ m)
    (f : (FanRoot G x y).Adj u t) (htm : φ.Missing t m) :
    (φ.twoColour m γ).Reachable t x := by
  classical
  have hf := r36c_owner_retained_low_gamma hc hxy hx hu ht htx φ γ hpx e hmy he f
  have hmg : m ≠ γ := fun h => htm f.symm ((φ.symmetric f).symm.trans (hf.trans h.symm))
  by_contra hn
  let ψ := φ.kempeSwap m γ t
  have hx' : ¬ ψ.Missing x γ := fun h => hpx
    ((φ.missing_kempeSwap_of_not_reachable m γ γ t x hn).1 h)
  have he' : ψ.colour e = φ.colour e := r36c_colour_swap_other φ m γ t e hem he
  have hy' : ψ.Missing y (ψ.colour e) := by
    rw [he']
    exact (r36c_missing_iff_swap_other φ m γ (φ.colour e) t y hem he).2 hmy
  have hreach : (φ.twoColour m γ).Reachable t u :=
    (show (φ.twoColour m γ).Adj t u from ⟨f.symm, .inr ((φ.symmetric f).symm.trans hf)⟩).reachable
  have hf' : ψ.colour f = m := by
    rw [φ.kempeSwap_colour_of_reachable m γ f hreach,hf,Equiv.swap_apply_right]
  exact hmg (hf'.symm.trans (r36c_owner_retained_low_gamma hc hxy hx hu ht htx
    ψ γ hx' e hy' (he'.trans_ne he) f))

end Main7A2
#print axioms Main7A2.r36c_owner_retained_low_link
