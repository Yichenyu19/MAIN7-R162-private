import Main7A2.R27CBetaKiteRerootLink

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y c u s t r z : V} {β δ : Fin k}

/-- The entire normalized physical kite is impossible, in either orientation
of the beta/delta chain. The normalization is an explicit hypothesis, not
a claim that every initial kite table already has these colours. -/
theorem beta_normalized_kite_impossible (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hnd : [x,y,c,u,s,t,r,z].Nodup)
    (hxy : G.Adj x y) (hxc : (FanRoot G x y).Adj x c)
    (hfull : ∀ q, ¬ T.col.Missing c q)
    (e : (FanRoot G x y).Adj y u) (e₂ : (FanRoot G x y).Adj c u)
    (f : (FanRoot G x y).Adj u s) (g : (FanRoot G x y).Adj s t)
    (j : (FanRoot G x y).Adj u r) (l : (FanRoot G x y).Adj r z)
    (hf : T.col.colour f = β) (hj : T.col.colour j = δ)
    (hg : T.col.colour l = T.col.colour g)
    (hta : T.col.Missing t (T.col.colour e)) (htb : T.col.Missing t β)
    (hza : T.col.Missing z (T.col.colour e)) (hzb : T.col.Missing z β)
    (hzd : T.col.Missing z δ)
    (htτ : T.col.Missing t (T.col.colour e₂))
    (hzτ : T.col.Missing z (T.col.colour e₂))
    (hγβ : T.col.colour g ≠ β) (hγδ : T.col.colour g ≠ δ)
    (hαδ : T.col.colour e ≠ δ) (hδβ : δ ≠ β) : False := by
  classical
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hnd
  have hxy' : x ≠ y := hxy.ne
  have hxu : x ≠ u := by tauto
  have hxs : x ≠ s := by tauto
  have hxt : x ≠ t := by tauto
  have hxr : x ≠ r := by tauto
  have hxz : x ≠ z := by tauto
  have hys : y ≠ s := by tauto
  have hyt : y ≠ t := by tauto
  have hut : u ≠ t := by tauto
  have hyr : y ≠ r := by tauto
  have hyz : y ≠ z := by tauto
  have huz : u ≠ z := by tauto
  have htz : t ≠ z := by tauto
  have hcs : c ≠ s := by tauto
  have hct : c ≠ t := by tauto
  have hcr : c ≠ r := by tauto
  have hcz : c ≠ z := by tauto
  have hyc : y ≠ c := by tauto
  have hαβ : T.col.colour e ≠ β := (T.missY β).2 rfl e
  have hαγ : T.col.colour e ≠ T.col.colour g :=
    fun h => hta g.symm ((T.col.symmetric g).symm.trans h.symm)
  have hτβ : T.col.colour e₂ ≠ β := by
    intro h
    exact T.col.proper e₂.symm f (by tauto)
      ((T.col.symmetric e₂).symm.trans (h.trans hf.symm))
  have hτδ : T.col.colour e₂ ≠ δ := by
    intro h
    exact T.col.proper e₂.symm j (by tauto)
      ((T.col.symmetric e₂).symm.trans (h.trans hj.symm))
  have hτγ : T.col.colour e₂ ≠ T.col.colour g :=
    fun h => htτ g.symm ((T.col.symmetric g).symm.trans h.symm)
  have hlink := beta_two_arm_root_link T hG hxy' hxu hxs hxt hxr hxz
    hys hyt hut hyr hyz huz htz e f g j l hf hj hg hta htb hza hzb hzd
    hγβ hγδ hαδ hδβ
  have hsep := beta_two_arm_cut_separation T hG hxy' hxu hxs hxt
    hys hyt hut hyr huz htz e f g j l hf hg hta htb hza hγβ
  have hdisj := beta_kite_cut_either T hG hxr hyr hxy' e j l hj hαδ
    (by rw [hg]; exact hγδ) (by rw [hg]; exact hγβ) hδβ hlink
  let ρ := T.col.restrict (armCut_le (G:=G) (x:=x) (y:=y) (u:=u) (s:=r) (t:=z))
  by_cases hx : (ρ.twoColour δ β).Reachable u x
  · exact beta_kite_refill T hG hxu.symm hxy' hxr e j l rfl hj hg hzb hzd
      hαβ hαγ hαδ hγβ hγδ hδβ hsep.1 hsep.2 hx
  have hy := hdisj.resolve_left hx
  obtain ⟨U,hmv,hfill⟩ := beta_switch_root T hxy hxc hfull
  have hnewlink := beta_kite_reroot_cut_link T U hmv hfill hxy hyc hxc.ne
    hxu hxr hxz e₂ hτδ hτβ hy hx
  have e' : (FanRoot G x c).Adj c u :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp e₂).1.symm hxu.symm e₂.ne.symm).symm
  have f' : (FanRoot G x c).Adj u s :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1 hxu.symm e₂.ne.symm
  have g' : (FanRoot G x c).Adj s t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1 hxs.symm hcs.symm
  have j' : (FanRoot G x c).Adj u r :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp j).1 hxu.symm e₂.ne.symm
  have l' : (FanRoot G x c).Adj r z :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp l).1 hxr.symm hcr.symm
  have he' := hmv.colour_kept e₂ e'
  have hf' := (hmv.colour_kept f f').trans hf
  have hg' := hmv.colour_kept g g'
  have hj' := (hmv.colour_kept j j').trans hj
  have hl' := (hmv.colour_kept l l').trans (hg.trans hg'.symm)
  have htτ' : U.col.Missing t (U.col.colour e') := by
    rw [he']
    exact hmv.missing_away hxt.symm hyt.symm htτ
  have hzτ' : U.col.Missing z (U.col.colour e') := by
    rw [he']
    exact hmv.missing_away hxz.symm hyz.symm hzτ
  have htb' := hmv.missing_away hxt.symm hyt.symm htb
  have hzb' := hmv.missing_away hxz.symm hyz.symm hzb
  have hzd' := hmv.missing_away hxz.symm hyz.symm hzd
  have hγβ' : U.col.colour g' ≠ β := hg' ▸ hγβ
  have hγδ' : U.col.colour g' ≠ δ := hg' ▸ hγδ
  have hτβ' : U.col.colour e' ≠ β := he' ▸ hτβ
  have hτδ' : U.col.colour e' ≠ δ := he' ▸ hτδ
  have hτγ' : U.col.colour e' ≠ U.col.colour g' := by
    rw [he',hg']
    exact hτγ
  have hsep' := beta_two_arm_cut_separation U hG hxc.ne hxu hxs hxt
    hcs hct hut hcr huz htz e' f' g' j' l' hf' hl' htτ' htb' hzτ' hγβ'
  exact beta_kite_refill U hG hxu.symm hxc.ne hxr e' j' l' rfl hj' hl'
    hzb' hzd' hτβ' hτγ' hτδ' hγβ' hγδ' hδβ hsep'.1 hsep'.2 hnewlink

end Main7A2
#print axioms Main7A2.beta_normalized_kite_impossible
