import Main7A2.AuditFiveSixOneRetainedPayment
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All remote low legs of retained stems lie in the very same
complete common-colour component as the retained six leaf. -/
theorem five_six_one_retained_leg_component (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    {a : Fin 7} (ha : φ.Missing s a) :
    (φ.twoColour a (φ.colour g)).Reachable s z := by
  classical
  let b := φ.colour g
  have haR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl ha
  have hbR := five_six_one_retained_six_no_double_arm hc e hx hy hxw hxz hyz hz hs hsx
    φ f g l hf hl
  have hba := five_six_one_retained_leg_ne hc e hx hy hxw hxz hyz hz hs hsx
    φ f g l hf hl ha
  by_contra hn
  have hzs : ¬ (φ.twoColour a b).Reachable z s := fun h => hn h.symm
  let ψ := φ.kempeSwap a b z
  have hR : commonPresent ψ = commonPresent φ := common_palette_swap_common φ a b z haR hbR
  have hcol {u v : V} (ed : (FanRoot G x y).Adj u v)
      (hout : φ.colour ed ∉ commonPresent φ) : ψ.colour ed = φ.colour ed := by
    by_cases hr : (φ.twoColour a b).Reachable z u
    · have h1 : φ.colour ed ≠ a := fun h => hout (h.symm ▸ haR)
      have h2 : φ.colour ed ≠ b := fun h => hout (h.symm ▸ hbR)
      rw [φ.kempeSwap_colour_of_reachable a b ed hr, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact φ.kempeSwap_colour_of_not_reachable a b ed hr
  have hf' : ψ.colour f ∉ commonPresent ψ := by rw [hR,hcol f hf]; exact hf
  have hl' : ψ.colour l ∉ commonPresent ψ := by rw [hR,hcol l hl]; exact hl
  have ha' : ψ.Missing s a :=
    (φ.missing_kempeSwap_of_not_reachable a b a z s hzs).2 ha
  have hzw : (φ.twoColour a b).Reachable z w :=
    (show (φ.twoColour a b).Adj z w from ⟨g.symm,.inr (φ.symmetric g.symm)⟩).reachable
  have hg' : ψ.colour g = a := by
    rw [φ.kempeSwap_colour_of_reachable a b g hzw]
    change Equiv.swap a b b = a
    exact Equiv.swap_apply_right a b
  exact (five_six_one_retained_leg_ne hc e hx hy hxw hxz hyz hz hs hsx ψ f g l hf' hl' ha') hg'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_one_retained_leg_component
