import Main7A2.R42COutsidePaletteVacancy
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All outside vacancies of the cubic are locked to the six leaf
against the latter's own vacancy. No assumption on which root
misses the two exchanged colours is needed. -/
theorem r42c_common_six_cubic_all_outside_links (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ∈ commonPresent φ)
    {b m : Fin 7} (hsb : φ.Missing s b) (hmz : φ.Missing z m) :
    (φ.twoColour b m).Reachable s z := by
  classical
  by_contra hsep
  have hb := r42c_common_six_missing_outside hc hz2 e hx hy hwC hz ezw hs φ f hf l hl hsb
  have hmout : m ∉ commonPresent φ := fun h =>
    r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf m h hmz
  let ψ := φ.kempeSwap b m s
  have hR := common_palette_swap_outside hc e φ s hb hmout
  have hf' := outside_swap_keeps_outside hc e φ s hb hmout f hf
  have hl' : ψ.colour l ∈ commonPresent ψ := by
    rw [hR]
    by_cases hr : (φ.twoColour b m).Reachable s y
    · have hcb : φ.colour l ≠ b := fun h => hb (h ▸ hl)
      have hcm : φ.colour l ≠ m := fun h => hmout (h ▸ hl)
      rw [φ.kempeSwap_colour_of_reachable b m l hr,Equiv.swap_apply_of_ne_of_ne hcb hcm]
      exact hl
    · rw [φ.kempeSwap_colour_of_not_reachable b m l hr]
      exact hl
  have hmz' := (φ.missing_kempeSwap_of_not_reachable b m m s z hsep).2 hmz
  have hms' : ψ.Missing s m :=
    (φ.missing_kempeSwap b m m s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_right]; exact hsb)
  exact r42c_common_six_vacancy_present_at_cubic hc hz2 e hx hy hwC hz ezw hs ψ f hf' l hl' hms' hmz'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r42c_common_six_cubic_all_outside_links
