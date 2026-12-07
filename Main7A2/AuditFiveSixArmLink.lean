import Main7A2.AuditFiveSixCommonSwap
import Main7A2.R24CProtectedRootNormalization
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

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




/-- A common/outside swap away from the root missing the outside
colour preserves the entire common palette. -/
theorem common_outside_swap_preserve (hc : SevenCritical G)
    {x y z r : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {m γ : Fin 7} (hγR : γ ∈ commonPresent φ)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m)
    (hnot : ¬ (φ.twoColour m γ).Reachable z r) :
    commonPresent (φ.kempeSwap m γ z) = commonPresent φ := by
  classical
  have hmout : m ∉ commonPresent φ := by
    intro h
    rcases hr with rfl | rfl
    · exact (mem_filter.mp h).2.1 hm
    · exact (mem_filter.mp h).2.2 hm
  obtain ⟨_,hpx,hpy⟩ := mem_filter.mp hγR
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
  have hx' := swap_gamma_present φ m γ z x hpx (hsep x (.inl rfl))
  have hy' := swap_gamma_present φ m γ z y hpy (hsep y (.inr rfl))
  have hsub : commonPresent φ ⊆ commonPresent ψ := by
    intro c h
    obtain ⟨_,hcx,hcy⟩ := mem_filter.mp h
    by_cases he : c = γ
    · subst c
      exact mem_filter.mpr ⟨mem_univ _,hx',hy'⟩
    have hcm : c ≠ m := fun he => hmout (he ▸ h)
    have hp (v : V) (hv : ¬ φ.Missing v c) : ¬ ψ.Missing v c := by
      intro hn
      by_cases hh : (φ.twoColour m γ).Reachable z v
      · have hh' := (φ.missing_kempeSwap m γ c z v hh).1 hn
        rw [Equiv.swap_apply_of_ne_of_ne hcm he] at hh'
        exact hv hh'
      · exact hv ((φ.missing_kempeSwap_of_not_reachable m γ c z v hh).1 hn)
    exact mem_filter.mpr ⟨mem_univ _,hp x hcx,hp y hcy⟩
  have hc1 := commonPresent_card hc e φ
  have hc2 := commonPresent_card hc e ψ
  have hR : commonPresent ψ = commonPresent φ :=
    (eq_of_subset_of_card_le hsub (by omega)).symm

  exact hR

/-- A retained double arm ending at a five-vertex missing the
common palette forces a complete chain to the missing root, for
every outside colour not on its two edges. -/
theorem five_six_retained_arm_link (hc : SevenCritical G)
    {x y w z r : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {m γ : Fin 7} (hγ : γ ∈ commonPresent φ)
    (hfm : φ.colour f ≠ m) (hgm : φ.colour g ≠ m)
    (hr : r = x ∨ r = y) (hm : φ.Missing r m)
    (hzm : ¬ φ.Missing z m) :
    (φ.twoColour m γ).Reachable z r := by
  classical
  by_contra hn
  let ψ := φ.kempeSwap m γ z
  have hR : commonPresent ψ = commonPresent φ :=
    common_outside_swap_preserve hc e φ hγ hr hm hn
  have hcol {a b : V} (ed : (FanRoot G x y).Adj a b)
      (h1 : φ.colour ed ≠ m) (h2 : φ.colour ed ≠ γ) :
      ψ.colour ed = φ.colour ed := by
    by_cases h : (φ.twoColour m γ).Reachable z a
    · rw [φ.kempeSwap_colour_of_reachable m γ ed h,Equiv.swap_apply_of_ne_of_ne h1 h2]
    · exact φ.kempeSwap_colour_of_not_reachable m γ ed h
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,hcol f hfm (fun h => hf (h.symm ▸ hγ))]
    exact hf
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR,hcol g hgm (fun h => hg (h.symm ▸ hγ))]
    exact hg
  have hnew := five_six_five_arm_missing_common hc e hx hy hxw hxz hyz hz ψ f g hf' hg' γ
    (hR.symm ▸ hγ)
  have hmiss := (φ.missing_kempeSwap m γ γ z z SimpleGraph.Reachable.rfl).1 hnew
  rw [Equiv.swap_apply_right] at hmiss
  exact hzm hmiss

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.common_outside_swap_preserve
#print axioms Main7A2.AuditSpecial.five_six_retained_arm_link
