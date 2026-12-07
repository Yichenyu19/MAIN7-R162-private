import Main7A2.R46CSixLegNormalize
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- One actual pivot makes the old common stem retained. A
retained exterior arm in the new 7--6 table cannot have a
vacancy outside the new common palette. -/
theorem r46c_six_mixed_prepared (hc : SevenCritical G)
    {x y w u z t : V} (R : SixFourRoot G x y)
    (hw : G.degree w = 7) (hu : G.degree u = 7)
    (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c k m : Fin 7}
    (P : QuarticPalette φ a b c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f = a) (hg : φ.colour g = c)
    (hj : φ.colour j = c) (hd : φ.colour d = k)
    (hza : φ.Missing z a) (hky : φ.Missing y k)
    (hmt : φ.Missing t m) (hm : φ.Missing y m ∨ m = c) : False := by
  classical
  have huz : u ≠ z := by intro h; rw [h] at hu; omega
  have hwt : w ≠ t := by intro h; rw [h] at hw; omega
  have hma : m ≠ a := hm.elim (fun h => (P.missing_y_ne hc h).1) (fun h => h ▸ P.ca)
  have e' := (fanRoot_adj_iff.mp f).1.symm
  have j' : (FanRoot G w y).Adj y u :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1.symm hwu.symm j.ne.symm).symm
  have d' : (FanRoot G w y).Adj u t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp d).1 hwu.symm j.ne.symm
  obtain ⟨ψ,hkeep,hy,haway,hx,hfill,hleg,hwc,hzc⟩ :=
    quartic_arm_pivot φ R.edge f g hxz.symm hyz.symm (hf.symm ▸ P.ax) (hf.symm ▸ hza)
  have hwc' : ψ.Missing w c := hg ▸ hwc
  have hj' := (hkeep j j' (quartic_pair_ne f.ne hyz)).trans hj
  have hd' := (hkeep d d' (quartic_pair_ne hwu.symm huz)).trans hd
  have hmt' := haway hyt.symm hxt.symm (hf.symm ▸ hma) hmt
  have hjout : ψ.colour j' ∉ commonPresent ψ := by
    rw [hj']; exact fun h => (mem_filter.mp h).2.1 hwc'
  have hdout : ψ.colour d' ∉ commonPresent ψ := by
    rw [hd']; exact fun h => (mem_filter.mp h).2.2 (hy k hky)
  have hR := AuditGeneralPalette.r46c_retained_arm_missing_subset hc.no_seven_colour e' (by omega : G.degree w ≤ 7) (by rw [R.dy]; decide) hwu hwt hyt
    ψ j' d' hjout hdout hmt'
  rcases hm with hm | hm
  · exact (mem_filter.mp hR).2.2 (hy m hm)
  · exact (mem_filter.mp hR).2.1 (hm.symm ▸ hwc')

/-- A retained full support and a common-colour full support
cannot both have an exterior low arm in a true 4--6 table. -/
theorem r46c_six_mixed_impossible (hc : SevenCritical G)
    {x y w u z t : V} (R : SixFourRoot G x y)
    (hw : G.degree w = 7) (hu : G.degree u = 7)
    (hxw : x ≠ w) (hwu : w ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (P : QuarticPalette φ a b c)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f = a) (hj : φ.colour j = c) : False := by
  classical
  have hg := R.retained_leg hc hxw hxz hyz hz φ P.common f g (hf.trans_ne P.ca.symm)
  have hd : φ.colour d ≠ c := fun h =>
    φ.proper d j.symm (Ne.symm hyt) (h.trans (hj.symm.trans (φ.symmetric j.symm).symm))
  obtain ⟨ρ,P',hy,hs,he,hky⟩ := r46c_six_normalize_leg_y hc R hxt hyt ht φ P d hd
  let k := ρ.colour d
  have hf' := (hs f).trans hf
  have hj' := (hs j).trans hj
  have hg' := he g hg
  obtain ⟨ψ,hX,hY,hS,hE,hza⟩ := r39c_six_prepare_a hc R hxz hyz hz ρ P' hky
    (fun h => h g.symm ((ρ.symmetric g.symm).trans hg'))
  have P'' := P'.transfer hX hY
  have hf'' := (hS f).trans hf'
  have hj'' := (hS j).trans hj'
  have hg'' := (hE g (.inl hg')).trans hg'
  have hd'' : ψ.colour d = k := hE d (.inr rfl)
  have hky' : ψ.Missing y k := (hY k).2 hky
  by_cases h : ∃ m, ψ.Missing t m ∧ (ψ.Missing y m ∨ m = c)
  · obtain ⟨m,hm,hmy⟩ := h
    exact r46c_six_mixed_prepared hc R hw hu hwu hxz hxt hyz hyt hz ht ψ P''
      f g j d hf'' hg'' hj'' hd'' hza hky' hm hmy
  obtain ⟨m,hmt,hmn⟩ := r39c_six_low_missing_avoiding R hxt hyt ht ψ {a} (by simp)
  have hma : m ≠ a := by simpa using hmn
  have hmc : m ≠ c := fun he => h ⟨m,hmt,.inr he⟩
  have hmx := (R.coverage hc ψ P''.common hmc).resolve_right
    (fun hm => h ⟨m,hmt,.inl hm⟩)
  obtain ⟨p,hpy,hpn⟩ := r39c_six_y_missing_avoiding R ψ {k} (by simp)
  have hpk : p ≠ k := by simpa using hpn
  obtain ⟨χ,hX',hY',hS',hE',hM',_,hpt⟩ :=
    quartic_exterior_swap hc R.edge hxt.symm hyt.symm ψ hmx hpy (.inl hmt)
  have P''' := P''.transfer hX' hY'
  obtain ⟨hpa,hpb,hpc⟩ := P''.missing_y_ne hc hpy
  have hkm : k ≠ m := fun he => hc.no_seven_colour ⟨ψ.restoreEdge m hmx (he ▸ hky')⟩
  have hg''' := (hE' g (hg''.trans_ne hmc.symm) (hg''.trans_ne hpc.symm)).trans hg''
  have hd''' := (hE' d (hd''.trans_ne hkm) (hd''.trans_ne hpk.symm)).trans hd''
  exact r46c_six_mixed_prepared hc R hw hu hwu hxz hxt hyz hyt hz ht χ P'''
    f g j d ((hS' f).trans hf'') hg''' ((hS' j).trans hj'') hd'''
    (hM' hma.symm hpa.symm hza) ((hY' k).2 hky') (hpt.2 hmt)
    (.inl ((hY' p).2 hpy))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_six_mixed_prepared
#print axioms Main7A2.AuditSpecial.r46c_six_mixed_impossible
