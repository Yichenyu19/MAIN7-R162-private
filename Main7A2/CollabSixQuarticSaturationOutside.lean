import Main7A2.CollabSixQuarticSaturationPalette
import Main7A2.R46CGenericPivot
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.Collab
open Main7A2.AuditGeneralPalette
open Main7A2.AuditSpecial (r46c_generic_exterior_separation r46c_generic_exterior_swap)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem six_quartic_swap_edge_fixed {P : SimpleGraph V} (φ : ProperEdgeColouring P 6)
    (a b : Fin 6) (r : V) {v w : V} (e : P.Adj v w)
    (ha : φ.colour e ≠ a) (hb : φ.colour e ≠ b) :
    (φ.kempeSwap a b r).colour e = φ.colour e := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b e hr,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b e hr

namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem y_missing_avoiding (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (K : Finset (Fin 6)) (hK : K.card ≤ 2) :
    ∃ p, φ.Missing y p ∧ p ∉ K := by
  classical
  have h := φ.degree_add_fanMissing S.edge y
  simp only [S.dy,or_true,ite_true] at h
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (φ.retainedMissing univ y).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem low_missing_avoiding {z : V} (hwz : w ≠ z) (hyz : y ≠ z)
    (hz : G.degree z ≤ 4) (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (K : Finset (Fin 6)) (hK : K.card ≤ 1) :
    ∃ p, φ.Missing z p ∧ p ∉ K := by
  classical
  have h := φ.degree_add_fanMissing S.edge z
  simp only [hwz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at h
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show K.card < (φ.retainedMissing univ z).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem retained_stem_colour (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} {b : Fin 6} (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (hf : φ.colour f ∉ commonPresent φ) :
    φ.colour f = b := by
  classical
  have h : φ.Missing w (φ.colour f) := by
    by_contra hn
    exact hf (mem_filter.mpr ⟨mem_univ _,hn,fun h => h f rfl⟩)
  have hm : φ.colour f ∈ φ.retainedMissing univ w := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [S.root_missing_eq φ hb,mem_singleton] at hm
  exact hm

/-- When a retained exterior leg uses a four-side missing
colour, a different four-side vacancy at the first saturated
leaf gives a contradiction in one actual root component. -/
theorem outside_leg_no_leaf_y_vacancy (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {b p : Fin 6} (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hgy : φ.Missing y (φ.colour g))
    (hp : φ.Missing y p) (hps : φ.Missing s p) (hpg : p ≠ φ.colour g) : False := by
  classical
  let c := φ.colour S.legS
  let k := φ.colour g
  have hcR := S.legS_common hc φ
  have hpc : p ≠ c := by
    intro h
    apply (mem_filter.mp hcR).2.2
    change φ.Missing y c
    rw [← h]
    exact hp
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbc : b ≠ c := fun h => hb S.legS h.symm
  have hkc : k ≠ c := by
    intro h
    apply (mem_filter.mp hcR).2.2
    change φ.Missing y c
    rw [← h]
    exact hgy
  have hfout : φ.colour f ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 (hf.symm ▸ hb)
  have hgout : φ.colour g ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hgy
  have hsubset : φ.retainedMissing univ z ⊆ commonPresent φ := by
    intro a ha
    exact r46c_retained_arm_missing_subset hc.no_six_colour S.edge (by rw [S.dw]) (by rw [S.dy]; decide) hwu hwz hyz φ f g hfout hgout (mem_filter.mp ha).2
  have hcount := φ.degree_add_fanMissing S.edge z
  simp only [hwz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  have hC := commonPresent_card hc.no_six_colour S.edge φ
  rw [S.dw,S.dy] at hC
  have heq : φ.retainedMissing univ z = commonPresent φ :=
    eq_of_subset_of_card_le hsubset (by omega)
  have hzc : φ.Missing z c := (mem_filter.mp (heq.symm ▸ hcR)).2
  have hzp : ¬ φ.Missing z p := fun h =>
    (mem_filter.mp (hsubset (mem_filter.mpr ⟨mem_univ _,h⟩))).2.2 hp
  have hsz : s ≠ z := by
    intro h
    subst z
    exact hzc S.legS.symm (φ.symmetric S.legS.symm)
  have hys := (fanRoot_spoke_iff.mp S.legS).2.symm
  have hL : (φ.twoColour p c).Reachable y s :=
    (S.common_root_link hc φ hp hcR).trans
      (show (φ.twoColour p c).Adj w s from ⟨S.legS,.inr rfl⟩).reachable
  have hsep := φ.three_kempe_ends_separate hys hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hps (fun h => h S.legS.symm (φ.symmetric S.legS.symm)))
    (NearOrbit.endpoint_of_present_missing φ hzp hzc) hL
  let ψ := φ.kempeSwap p c y
  have hb' := missing_swap_fixed_colour φ p c b y w hpb.symm hbc hb
  have hf' : ψ.colour f = b :=
    (six_quartic_swap_edge_fixed φ p c y f (hf.trans_ne hpb.symm) (hf.trans_ne hbc)).trans hf
  have hg' : ψ.colour g = k :=
    six_quartic_swap_edge_fixed φ p c y g hpg.symm hkc
  have hgy' : ψ.Missing y k := missing_swap_fixed_colour φ p c k y y hpg.symm hkc hgy
  have hcy' : ψ.Missing y c :=
    (φ.missing_kempeSwap p c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hp)
  have hzc' := (φ.missing_kempeSwap_of_not_reachable p c c y z hsep).2 hzc
  have hfout' : ψ.colour f ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.1 (hf'.symm ▸ hb')
  have hgout' : ψ.colour g ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.2 (hg'.symm ▸ hgy')
  exact (mem_filter.mp (r46c_retained_arm_missing_subset hc.no_six_colour S.edge (by rw [S.dw]) (by rw [S.dy]; decide)
    hwu hwz hyz ψ f g hfout' hgout' hzc')).2.2 hcy'

/-- Saturation excludes every retained low leg coloured
outside the common pair. No low-endpoint identity is assumed. -/
theorem retained_leg_common (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f ∉ commonPresent φ) : φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hgout
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hfb := S.retained_stem_colour φ hwb f hf
  let k := φ.colour g
  have hkb : k ≠ b := fun h => φ.proper g f.symm hyz.symm
    (h.trans (hfb.symm.trans (φ.symmetric f.symm).symm))
  have hky : φ.Missing y k := by
    rcases S.colour_cases hc φ hwb k with h | h | h | h
    · exact False.elim (hkb h)
    · apply False.elim
      apply hgout
      change k ∈ commonPresent φ
      rw [h]
      exact S.legS_common hc φ
    · apply False.elim
      apply hgout
      change k ∈ commonPresent φ
      rw [h]
      exact S.legT_common hc φ
    · exact h
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hsw := S.legS.ne.symm
  have beta_bad (ρ : ProperEdgeColouring (FanRoot G w y) 6)
      (hb' : ρ.Missing w b) (hfb' : ρ.colour f = b)
      (hg' : ρ.colour g = k) (hky' : ρ.Missing y k)
      (hsb : ρ.Missing s b) : False := by
    obtain ⟨p,hp,hpn⟩ := S.y_missing_avoiding ρ {k} (by simp)
    have hpk : p ≠ k := by simpa using hpn
    obtain ⟨ψ,hx,hy,hs,he,_,_,hps⟩ :=
      r46c_generic_exterior_swap hc.no_six_colour S.edge hsw hsy ρ hb' hp (.inl hsb)
    have hd' : ψ.colour g = k := (he g (hg'.trans_ne hkb) (hg'.trans_ne hpk.symm)).trans hg'
    exact S.outside_leg_no_leaf_y_vacancy hc hwu hwz hyz hz ψ
      ((hx b).2 hb') f g ((hs f).trans hfb') (hd'.symm ▸ ((hy k).2 hky'))
      ((hy p).2 hp) (hps.2 hsb) (fun h => hpk (h.trans hd'))
  obtain ⟨m,hms,hmn⟩ := S.low_missing_avoiding hsw.symm hsy.symm S.ds φ {φ.colour S.legT} (by simp)
  rcases S.colour_cases hc φ hwb m with hm | hm | hm | hm
  · exact beta_bad φ hwb hfb rfl hky (hm ▸ hms)
  · exact hms S.legS.symm ((φ.symmetric S.legS.symm).trans hm.symm)
  · exact hmn (by simp [hm])
  by_cases hmk : m = k
  · have hks : φ.Missing s k := hmk ▸ hms
    obtain ⟨hwsep,hysep⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ hsw hsy hwb hky (.inr hks)
    let ψ := φ.kempeSwap b k s
    have hfb' : ψ.colour f = b := (φ.kempeSwap_colour_of_not_reachable b k f hysep).trans hfb
    have hyu : (φ.twoColour b k).Reachable y u :=
      (show (φ.twoColour b k).Adj y u from ⟨f,.inl hfb⟩).reachable
    have husep : ¬ (φ.twoColour b k).Reachable s u := fun h => hysep (h.trans hyu.symm)
    have hg' : ψ.colour g = k := φ.kempeSwap_colour_of_not_reachable b k g husep
    have hsb' : ψ.Missing s b :=
      (φ.missing_kempeSwap b k b s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hks)
    exact beta_bad ψ ((φ.missing_kempeSwap_of_not_reachable b k b s w hwsep).2 hwb)
      hfb' hg' ((φ.missing_kempeSwap_of_not_reachable b k k s y hysep).2 hky) hsb'
  · exact S.outside_leg_no_leaf_y_vacancy hc hwu hwz hyz hz φ hwb f g hfb hky hm hms hmk

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.outside_leg_no_leaf_y_vacancy
#print axioms Main7A2.Collab.SixQuarticSaturation.retained_leg_common
