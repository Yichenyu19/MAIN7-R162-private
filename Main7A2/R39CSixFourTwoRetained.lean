import Main7A2.R39CSixFourNormalize
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
/-- In a four-six fan two different retained full supports
cannot both have an exterior low neighbour. -/
theorem r39c_six_four_two_retained_impossible (hc : SevenCritical G)
    {x y w u z t : V} (R : SixFourRoot G x y)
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
  obtain ⟨ψ,P',hy,hs,he,hza,p,hpy,hpz⟩ := r39c_six_prepare_a_y hc R hxz hyz hz φ P
    (fun h => h g.symm ((φ.symmetric g.symm).trans hg))
  have hf' := (hs f).trans hf
  have hj' := (hs j).trans hj
  have hg' := he g hg
  have hd' := he d hd
  have hdis {m : Fin 7} (hmz : ψ.Missing z m) (hmt : ψ.Missing t m) : False :=
    R.retained_pair_no_shared_missing hc hxw hxu hxz hxt hyz hyt hzt hz ht ψ P'.common
      f g j d (hf'.trans_ne P'.ca.symm) (hj'.trans_ne P'.cb.symm) hmz hmt
  by_cases hq : ∃ q, ψ.Missing y q ∧ ψ.Missing t q
  · obtain ⟨q,hqy,hqt⟩ := hq
    have hpq : p ≠ q := fun h => hdis hpz (h.symm ▸ hqt)
    exact r39c_six_four_two_retained_prepared hc R hw hu hxw hwu hxz hxt hyz hyt hz ht
      ψ P' f g j d hf' hg' hj' hd' hza hpy hpz hqy hqt hpq
  obtain ⟨m,hmt,_⟩ := r39c_six_low_missing_avoiding R hxt hyt ht ψ ∅ (by simp)
  have hmc : m ≠ c := fun h => hmt d.symm ((ψ.symmetric d.symm).trans (hd'.trans h.symm))
  have hmx := (R.coverage hc ψ P'.common hmc).resolve_right (fun h => hq ⟨m,h,hmt⟩)
  have hma : m ≠ a := fun h => hdis hza (h ▸ hmt)
  obtain ⟨q,hqy,hqn⟩ := r39c_six_y_missing_avoiding R ψ {p} (by simp)
  have hqp : q ≠ p := by simpa using hqn
  have hpm : p ≠ m := fun h => hc.no_seven_colour ⟨ψ.restoreEdge m hmx (h ▸ hpy)⟩
  obtain ⟨ρ,hx',hy',hs',he',hm',_,hqt'⟩ :=
    quartic_exterior_swap hc R.edge hxt.symm hyt.symm ψ hmx hqy (.inl hmt)
  have P'' := P'.transfer hx' hy'
  have hqa := (P'.missing_y_ne hc hqy).1
  have hqc := (P'.missing_y_ne hc hqy).2.2
  exact r39c_six_four_two_retained_prepared hc R hw hu hxw hwu hxz hxt hyz hyt hz ht
    ρ P'' f g j d ((hs' f).trans hf')
    ((he' g (hg'.trans_ne hmc.symm) (hg'.trans_ne hqc.symm)).trans hg')
    ((hs' j).trans hj')
    ((he' d (hd'.trans_ne hmc.symm) (hd'.trans_ne hqc.symm)).trans hd')
    (hm' hma.symm hqa.symm hza) ((hy' p).2 hpy) (hm' hpm hqp.symm hpz)
    ((hy' q).2 hqy) (hqt'.2 hmt) hqp.symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r39c_six_four_two_retained_impossible
