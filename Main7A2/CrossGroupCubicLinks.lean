import Main7A2.CrossGroupCubicProjection
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupCubic
open AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

-- Same local endpoint proof as NearOrbitPhysicalSlots, without importing
-- its unrelated tight-contract dependency chain.
private theorem endpoint_missing_present {P : SimpleGraph V}
    (φ : ProperEdgeColouring P k) {a b : Fin k} {v : V}
    (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,Or.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

private theorem swap_gamma_present {P : SimpleGraph V}
    (φ : ProperEdgeColouring P k) (m γ : Fin k) (s v : V)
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
theorem common_outside_swap_preserve (hG : ¬ HasKColouring G k)
    {x y z r : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    {m γ : Fin k} (hγR : γ ∈ commonPresent φ)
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
        exact False.elim (hG ⟨φ.restoreEdge m hmv hm⟩)
      · subst v; subst r
        exact False.elim (hG ⟨φ.restoreEdge m hm hmv⟩)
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
  have hc1 := commonPresent_card hG e φ
  have hc2 := commonPresent_card hG e ψ
  have hR : commonPresent ψ = commonPresent φ :=
    (eq_of_subset_of_card_le hsub (by omega)).symm

  exact hR
theorem root_low_link (hG : ¬ HasKColouring G k)
    {x y z : V} (e : G.Adj x y) (hx : G.degree x=k)
    (hy : G.degree y=3) (hk : 4≤k) (hz : G.degree z+2≤k) (hyz : y≠z)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {c p : Fin k}
    (hc : c∈commonPresent φ) (hp : φ.Missing y p)
    (g : (FanRoot G x y).Adj x z) : (φ.twoColour p c).Reachable z y := by
  classical
  by_contra hsep
  have hg := root_low_stem hG e hx hy hk hz hyz φ hc g
  let ψ := φ.kempeSwap p c z
  have hR := common_outside_swap_preserve hG e φ hc (.inr rfl) hp hsep
  have hC : c∈commonPresent ψ := hR.symm ▸ hc
  have hzx : (φ.twoColour p c).Reachable z x :=
    (show (φ.twoColour p c).Adj z x from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hg)⟩).reachable
  have hg' : ψ.colour g=p := by
    rw [φ.kempeSwap_colour_of_reachable p c g hzx,hg,Equiv.swap_apply_right]
  have h := root_low_stem hG e hx hy hk hz hyz ψ hC g
  exact (mem_filter.mp hc).2.2 (hg'.symm.trans h ▸ hp)

theorem retained_low_link (hG : ¬ HasKColouring G k)
    {x y w t : V} (e : G.Adj x y) (hx : G.degree x=k)
    (hy : G.degree y=3) (hk : 4≤k) (ht : G.degree t+2≤k)
    (hxw : x≠w) (hxt : x≠t) (hyt : y≠t)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {c p : Fin k}
    (hc : c∈commonPresent φ) (hp : φ.Missing y p)
    (f : (FanRoot G x y).Adj y w) (d : (FanRoot G x y).Adj w t)
    (hf : φ.colour f≠c) : (φ.twoColour p c).Reachable t y := by
  classical
  by_contra hsep
  have hd := retained_low_leg hG e hx hy hk ht hxw hxt hyt φ hc f d hf
  let ψ := φ.kempeSwap p c t
  have hR := common_outside_swap_preserve hG e φ hc (.inr rfl) hp hsep
  have hC : c∈commonPresent ψ := hR.symm ▸ hc
  have hf' : ψ.colour f≠c := by rw [φ.kempeSwap_colour_of_not_reachable p c f hsep]; exact hf
  have htw : (φ.twoColour p c).Reachable t w :=
    (show (φ.twoColour p c).Adj t w from ⟨d.symm,.inr ((φ.symmetric d.symm).trans hd)⟩).reachable
  have hd' : ψ.colour d=p := by
    rw [φ.kempeSwap_colour_of_reachable p c d htw,hd,Equiv.swap_apply_right]
  have h := retained_low_leg hG e hx hy hk ht hxw hxt hyt ψ hC f d hf'
  exact (mem_filter.mp hc).2.2 (hd'.symm.trans h ▸ hp)

theorem no_shared_cubic_missing (hG : ¬ HasKColouring G k)
    {x y w z t : V} (e : G.Adj x y) (hx : G.degree x=k)
    (hy : G.degree y=3) (hk : 4≤k)
    (hz : G.degree z+2≤k) (ht : G.degree t+2≤k)
    (hxw : x≠w) (hxt : x≠t) (hyz : y≠z) (hyt : y≠t) (hzt : z≠t)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {c p : Fin k}
    (hc : c∈commonPresent φ) (hp : φ.Missing y p)
    (g : (FanRoot G x y).Adj x z)
    (f : (FanRoot G x y).Adj y w) (d : (FanRoot G x y).Adj w t)
    (hf : φ.colour f≠c) (hpz : φ.Missing z p) (hpt : φ.Missing t p) : False := by
  have hg := root_low_stem hG e hx hy hk hz hyz φ hc g
  have hd := retained_low_leg hG e hx hy hk ht hxw hxt hyt φ hc f d hf
  exact φ.three_kempe_ends_separate hyz hyt hzt
    (endpoint_missing_present φ hp (mem_filter.mp hc).2.2)
    (endpoint_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg)))
    (endpoint_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hd)))
    (root_low_link hG e hx hy hk hz hyz φ hc hp g).symm
    (retained_low_link hG e hx hy hk ht hxw hxt hyt φ hc hp f d hf).symm
end Main7A2.CrossGroupCubic
#print axioms Main7A2.CrossGroupCubic.common_outside_swap_preserve
#print axioms Main7A2.CrossGroupCubic.root_low_link
#print axioms Main7A2.CrossGroupCubic.retained_low_link
#print axioms Main7A2.CrossGroupCubic.no_shared_cubic_missing
