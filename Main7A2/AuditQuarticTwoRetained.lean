import Main7A2.AuditQuarticPivot
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A pivot, two protected swaps, and the inverse pivot exclude
two retained low arms with suitably prepared vacancies. -/
theorem quartic_two_retained_prepared (hc : SevenCritical G)
    {x y w u z t : V} (R : FourSixRoot G x y)
    (hw : G.degree w = 7) (hu : G.degree u = 7)
    (hxw : x ≠ w) (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c p q : Fin 7}
    (P : QuarticPalette φ a b c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f = a) (hg : φ.colour g = c)
    (hj : φ.colour j = b) (hd : φ.colour d = c)
    (hza : φ.Missing z a) (hpy : φ.Missing y p) (hpz : φ.Missing z p)
    (hqy : φ.Missing y q) (hqt : φ.Missing t q) (hpq : p ≠ q) : False := by
  classical
  have huz : u ≠ z := by intro h; rw [h] at hu; omega
  have hwt : w ≠ t := by intro h; rw [h] at hw; omega
  obtain ⟨hpa,hpb,hpc⟩ := P.missing_y_ne hc hpy
  obtain ⟨hqa,hqb,hqc⟩ := P.missing_y_ne hc hqy
  have e' := (fanRoot_adj_iff.mp f).1.symm
  have f' : (FanRoot G w y).Adj y x :=
    (fanRoot_adj_of_ne R.edge hxw R.edge.ne).symm
  have g' : (FanRoot G w y).Adj w z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1.symm g.ne.symm hyz.symm).symm
  have j' : (FanRoot G w y).Adj y u :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm hwu.symm j.ne.symm).symm
  have d' : (FanRoot G w y).Adj u t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp d).1 hwu.symm j.ne.symm
  obtain ⟨ψ,hkeep,hy,haway,hx,hfill,hleg,hwc,hzc⟩ :=
    quartic_arm_pivot φ R.edge f g hxz.symm hyz.symm (hf.symm ▸ P.ax) (hf.symm ▸ hza)
  have hwc' : ψ.Missing w c := hg ▸ hwc
  have hqyt := hy q hqy
  have hqt' := haway hyt.symm hxt.symm (hf.symm ▸ hqa) hqt
  have hpz' := haway hyz.symm hxz.symm (hf.symm ▸ hpa) hpz
  have hxb' := hx (hf.symm ▸ P.ab.symm) P.bx
  have hf' := (hfill f').trans hf
  have hg' := (hleg g').trans hf
  have hj' := (hkeep j j' (quartic_pair_ne f.ne hyz)).trans hj
  have hd' := (hkeep d d' (quartic_pair_ne hwu.symm huz)).trans hd
  obtain ⟨hqW,hqY⟩ := five_six_exterior_outside_swap hc e' ψ hwt.symm hyt.symm hwc' hqyt (.inr hqt')
  let χ := ψ.kempeSwap c q t
  have hχw : χ.Missing w c := (ψ.missing_kempeSwap_of_not_reachable c q c t w hqW).2 hwc'
  have hχy (r : Fin 7) (hr : φ.Missing y r) : χ.Missing y r :=
    (ψ.missing_kempeSwap_of_not_reachable c q r t y hqY).2 (hy r hr)
  have hχp : χ.Missing z p := missing_swap_fixed_colour ψ c q p t z hpc hpq hpz'
  have hχb : χ.Missing x b := missing_swap_fixed_colour ψ c q b t x P.cb.symm hqb.symm hxb'
  have hχf : χ.colour f' = a := (ψ.kempeSwap_colour_of_not_reachable c q f' hqY).trans hf'
  have hχg : χ.colour g' = a := (ψ.kempeSwap_colour_of_not_reachable c q g' hqW).trans hg'
  have hχj : χ.colour j' = b := (ψ.kempeSwap_colour_of_not_reachable c q j' hqY).trans hj'
  have htu : (ψ.twoColour c q).Reachable t u :=
    (show (ψ.twoColour c q).Adj t u from ⟨d'.symm,.inl ((ψ.symmetric d'.symm).trans hd')⟩).reachable
  have hχd : χ.colour d' = q := by
    rw [ψ.kempeSwap_colour_of_reachable c q d' htu,hd',Equiv.swap_apply_left]
  obtain ⟨hpW,hpY⟩ := five_six_exterior_outside_swap hc e' χ g.ne.symm hyz.symm hχw (hχy p hpy) (.inr hχp)
  let η := χ.kempeSwap c p z
  have hηw : η.Missing w c := (χ.missing_kempeSwap_of_not_reachable c p c z w hpW).2 hχw
  have hηz : η.Missing z c := (χ.missing_kempeSwap c p c z z SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_left]; exact hχp)
  have hηy (r : Fin 7) (hr : φ.Missing y r) : η.Missing y r :=
    (χ.missing_kempeSwap_of_not_reachable c p r z y hpY).2 (hχy r hr)
  have hηb : η.Missing x b := missing_swap_fixed_colour χ c p b z x P.cb.symm hpb.symm hχb
  have hηf : η.colour f' = a := (χ.kempeSwap_colour_of_not_reachable c p f' hpY).trans hχf
  have hηg : η.colour g' = a := (χ.kempeSwap_colour_of_not_reachable c p g' hpW).trans hχg
  have hηj : η.colour j' = b := (χ.kempeSwap_colour_of_not_reachable c p j' hpY).trans hχj
  have hηd : η.colour d' = q := by
    by_cases hr : (χ.twoColour c p).Reachable z u
    · rw [χ.kempeSwap_colour_of_reachable c p d' hr,hχd,Equiv.swap_apply_of_ne_of_ne hqc hpq.symm]
    · exact (χ.kempeSwap_colour_of_not_reachable c p d' hr).trans hχd
  obtain ⟨ξ,hcol,hkeep',hmiss,hwA,hzA⟩ := recolour_edge_exact η g' hηw hηz
  have hξf := (hkeep' f' (quartic_pair_ne f.ne hyz)).trans hηf
  have hξj := (hkeep' j' (quartic_pair_ne f.ne hyz)).trans hηj
  have hξd := (hkeep' d' (quartic_pair_ne hwu.symm huz)).trans hηd
  have hξw : ξ.Missing w a := hηg ▸ hwA
  have hξy (r : Fin 7) (hr : φ.Missing y r) : ξ.Missing y r :=
    hmiss (.inr ⟨f.ne,hyz⟩) (hηy r hr)
  have hξb : ξ.Missing x b := hmiss (.inl P.cb.symm) hηb
  obtain ⟨ω,hkeep'',hy'',haway'',hx'',hfill'',hωa⟩ :=
    quartic_move_root ξ e' f' (hξf.symm ▸ hξw)
  have hωb : ω.Missing x b := haway'' R.edge.ne hxw hξb
  have hωc := quartic_common_after_return R P (hξf ▸ hωa) hωb
    (fun r hr => (hy'' r).2 (hξy r hr))
  have hωj := (hkeep'' j' j).trans hξj
  have hωd := (hkeep'' d' d).trans hξd
  have hxu : x ≠ u := by intro h; have hx := R.dx; rw [h,hu] at hx; omega
  have hh := R.retained_leg hc hxu hxt hyt ht ω hωc j d (hωj.trans_ne P.cb.symm)
  exact hqc (hωd.symm.trans hh)

/-- In a four-six fan two different retained full supports
cannot both have an exterior low neighbour. -/
theorem quartic_two_retained_impossible (hc : SevenCritical G)
    {x y w u z t : V} (R : FourSixRoot G x y)
    (hw : G.degree w = 7) (hu : G.degree u = 7)
    (hxw : x ≠ w) (hxu : x ≠ u) (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (P : QuarticPalette φ a b c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f = a) (hj : φ.colour j = b) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ P.common f g (hf.trans_ne P.ca.symm)
  have hd := R.retained_leg hc hxu hxt hyt ht φ P.common j d (hj.trans_ne P.cb.symm)
  have hzt : z ≠ t := by
    intro h
    subst t
    exact φ.proper g.symm d.symm hwu
      ((φ.symmetric g.symm).trans (hg.trans (hd.symm.trans (φ.symmetric d.symm).symm)))
  obtain ⟨ψ,P',hy,hs,he,hza,p,hpy,hpz⟩ := quartic_prepare_a_y hc R hxz hyz hz φ P
    (fun h => h g.symm ((φ.symmetric g.symm).trans hg))
  have hf' := (hs f).trans hf
  have hj' := (hs j).trans hj
  have hg' := he g hg
  have hd' := he d hd
  have hdis {m : Fin 7} (hmz : ψ.Missing z m) (hmt : ψ.Missing t m) : False :=
    R.retained_pair_no_shared_missing hc hxw hxu hxz hxt hyz hyt hzt hz ht ψ P'.common
      f g j d (hf'.trans_ne P'.ca.symm) (hj'.trans_ne P'.cb.symm) hmz hmt
  obtain ⟨q,hqt,hqn⟩ := quartic_low_missing_avoiding R hxt hyt ht ψ {b} (by simp)
  have hqy : ψ.Missing y q := by
    rcases P'.colour_cases hc R q with h | h | h | h
    · exact False.elim (hdis hza (h ▸ hqt))
    · exact False.elim (hqn (by simp [h]))
    · exact False.elim (hqt d.symm ((ψ.symmetric d.symm).trans (hd'.trans h.symm)))
    · exact h
  have hpq : p ≠ q := fun h => hdis hpz (h.symm ▸ hqt)
  exact quartic_two_retained_prepared hc R hw hu hxw hwu hxz hxt hyz hyt hz ht
    ψ P' f g j d hf' hg' hj' hd' hza hpy hpz hqy hqt hpq

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.quartic_two_retained_prepared
#print axioms Main7A2.AuditSpecial.quartic_two_retained_impossible
