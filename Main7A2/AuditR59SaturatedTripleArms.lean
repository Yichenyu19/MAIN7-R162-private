import Main7A2.AuditR59SaturatedOutsideArms
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_six_three_legs_outside_y_missing (hc : SevenCritical G)
    {x y w z t r : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t) (hxr : x ≠ r)
    (hyz : y ≠ z) (hyt : y ≠ t) (hyr : y ≠ r)
    (hzt : z ≠ t) (hzr : z ≠ r) (htr : t ≠ r)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5) (hr : G.degree r ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t) (j : (FanRoot G x y).Adj w r)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hd : φ.colour d ∈ commonPresent φ) (hj : φ.colour j ∈ commonPresent φ)
    (hgy : φ.Missing y (φ.colour g)) : False := by
  classical
  let p := φ.colour g
  let m := φ.colour f
  have hmp : m ≠ p := hgy f
  have hmt : ¬ φ.Missing t m := fun h => hmp
    (five_six_common_leg_outside_missing_eq hc e hx hy hxw hxz hxt hyz hyt hzt
      hz ht φ f g d hf hg hd hf h)
  have hmr : ¬ φ.Missing r m := fun h => hmp
    (five_six_common_leg_outside_missing_eq hc e hx hy hxw hxz hxr hyz hyr hzr
      hz hr φ f g j hf hg hj hf h)
  have hpt := five_six_common_leg_missing_outside_colour hc e hx hy hxw hxz hxt
    hyz hyt hzt hz ht φ f g d hf hg hd
  have hpr := five_six_common_leg_missing_outside_colour hc e hx hy hxw hxz hxr
    hyz hyr hzr hz hr φ f g j hf hg hj
  have hyw : (φ.twoColour p m).Reachable y w :=
    (show (φ.twoColour p m).Adj y w from ⟨f,.inr rfl⟩).reachable
  have contradiction_of_separation {a : V} (hxa : x ≠ a) (hya : y ≠ a)
      (hza : z ≠ a) (ha : G.degree a ≤ 5)
      (k : (FanRoot G x y).Adj w a) (hk : φ.colour k ∈ commonPresent φ)
      (hpa : φ.Missing a p) (hsep : ¬ (φ.twoColour p m).Reachable a w) : False := by
    have hsepY : ¬ (φ.twoColour p m).Reachable a y := fun h => hsep (h.trans hyw)
    let ψ := φ.kempeSwap p m a
    have hR := common_palette_swap_outside hc e φ a hg hf
    have hf' : ψ.colour f ∉ commonPresent ψ := by
      rw [hR,φ.kempeSwap_colour_of_not_reachable p m f hsepY]
      exact hf
    have hgc : ψ.colour g = p := φ.kempeSwap_colour_of_not_reachable p m g hsep
    have hg' : ψ.colour g ∉ commonPresent ψ := by rw [hR,hgc]; exact hg
    have hk' : ψ.colour k ∈ commonPresent ψ := by
      rw [hR,φ.kempeSwap_colour_of_not_reachable p m k hsep]
      exact hk
    have hma : ψ.Missing a m :=
      (φ.missing_kempeSwap p m m a a SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hpa)
    have hmout : m ∉ commonPresent ψ := by rw [hR]; exact hf
    exact hmp ((five_six_common_leg_outside_missing_eq hc e hx hy hxw hxz hxa hyz hya hza
      hz ha ψ f g k hf' hg' hk' hmout hma).trans hgc)
  by_cases htw : (φ.twoColour p m).Reachable t w
  · have hrw : ¬ (φ.twoColour p m).Reachable r w := by
      intro h
      exact φ.three_kempe_ends_separate hyt hyr htr
        (NearOrbit.endpoint_of_missing_present φ hgy (fun h => h f rfl))
        (NearOrbit.endpoint_of_missing_present φ hpt hmt)
        (NearOrbit.endpoint_of_missing_present φ hpr hmr)
        (hyw.trans htw.symm) (hyw.trans h.symm)
    exact contradiction_of_separation hxr hyr hzr hr j hj hpr hrw
  · exact contradiction_of_separation hxt hyt hzt ht d hd hpt htw

/-- No retained five-six support can have three remote low legs:
one outside leg and two common legs are already inconsistent. -/
theorem five_six_three_legs_outside_common_impossible (hc : SevenCritical G)
    {x y w z t r : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t) (hxr : x ≠ r)
    (hyz : y ≠ z) (hyt : y ≠ t) (hyr : y ≠ r)
    (hzt : z ≠ t) (hzr : z ≠ r) (htr : t ≠ r)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5) (hr : G.degree r ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t) (j : (FanRoot G x y).Adj w r)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hd : φ.colour d ∈ commonPresent φ) (hj : φ.colour j ∈ commonPresent φ) : False := by
  classical
  by_cases hgy : φ.Missing y (φ.colour g)
  · exact five_six_three_legs_outside_y_missing hc e hx hy hxw hxz hxt hxr hyz hyt hyr
      hzt hzr htr hz ht hr φ f g d j hf hg hd hj hgy
  let m := φ.colour g
  have hmx : φ.Missing x m := by
    by_contra h
    exact hg (mem_filter.mpr ⟨mem_univ _,h,hgy⟩)
  have hmt := five_six_common_leg_missing_outside_colour hc e hx hy hxw hxz hxt
    hyz hyt hzt hz ht φ f g d hf hg hd
  have hycount := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hpm : p ≠ m := by intro h; apply hgy; change φ.Missing y m; rw [← h]; exact hpy
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc e φ hxt.symm hyt.symm hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p t
  have hR := common_palette_swap_outside hc e φ t hg hpout
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m p f hsep]
    exact hf
  have hg' : ψ.colour g ∉ commonPresent ψ :=
    outside_swap_keeps_outside hc e φ t hg hpout g hg
  have hd' : ψ.colour d ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc e φ hmx hpy t d hd]
    exact hd
  have hj' : ψ.colour j ∈ commonPresent ψ := by
    rw [hR,outside_swap_common_edge_fixed hc e φ hmx hpy t j hj]
    exact hj
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap m p p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmt)
  have hpout' : p ∉ commonPresent ψ := by rw [hR]; exact hpout
  have hcol := five_six_common_leg_outside_missing_eq hc e hx hy hxw hxz hxt hyz hyt hzt
    hz ht ψ f g d hf' hg' hd' hpout' hpt'
  have hgy' : ψ.Missing y (ψ.colour g) := hcol ▸ hpy'
  exact five_six_three_legs_outside_y_missing hc e hx hy hxw hxz hxt hxr hyz hyt hyr
    hzt hzr htr hz ht hr ψ f g d j hf' hg' hd' hj' hgy'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_three_legs_outside_y_missing
#print axioms Main7A2.AuditSpecial.five_six_three_legs_outside_common_impossible
