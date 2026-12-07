import Main7A2.R42CCommonSixVacancy
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The common six leaf's unique missing colour is exactly the
retained C cubic's unique presented outside colour. -/
theorem r42c_common_six_vacancy_present_at_cubic (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ∈ commonPresent φ)
    {b : Fin 7} (hsb : φ.Missing s b) : ¬ φ.Missing z b := by
  classical
  intro hzb
  have hb := r42c_common_six_missing_outside hc hz2 e hx hy hwC hz ezw hs φ f hf l hl hsb
  by_cases hby : φ.Missing y b
  · exact r42c_common_six_cubic_no_shared_y hc hz2 e hx hy hwC hz ezw hs φ f hf l hl hby hsb hzb
  have hbx : φ.Missing x b := by
    by_contra h
    exact hb (mem_filter.mpr ⟨mem_univ _,h,hby⟩)
  have hcount := r66_C_retained_y_missing_count hc hz2 e hx hy hwC hz ezw φ f hf
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y ∩ φ.retainedMissing univ z).card by omega)
  have hmy := (mem_filter.mp (mem_inter.mp hm).1).2
  have hmz := (mem_filter.mp (mem_inter.mp hm).2).2
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hmy
  have hsx : s ≠ x := by
    intro h
    subst s
    exact (fanRoot_adj_iff.mp l).2 (Sym2.eq_swap (a := y) (b := x))
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc e φ hsx l.ne.symm hbx hmy (.inl hsb)
  have hsepz : ¬ (φ.twoColour b m).Reachable s z := by
    intro h
    exact hsz (NearOrbit.isolated_of_two_missing φ hzb hmz h.symm)
  let ψ := φ.kempeSwap b m s
  have hR := common_palette_swap_outside hc e φ s hb hmout
  have hf' := outside_swap_keeps_outside hc e φ s hb hmout f hf
  have hl' : ψ.colour l ∈ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable b m l hsep]
    exact hl
  have hmy' := (φ.missing_kempeSwap_of_not_reachable b m m s y hsep).2 hmy
  have hmz' := (φ.missing_kempeSwap_of_not_reachable b m m s z hsepz).2 hmz
  have hms' : ψ.Missing s m :=
    (φ.missing_kempeSwap b m m s s SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_right]; exact hsb)
  exact r42c_common_six_cubic_no_shared_y hc hz2 e hx hy hwC hz ezw hs ψ f hf' l hl' hmy' hms' hmz'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r42c_common_six_vacancy_present_at_cubic
