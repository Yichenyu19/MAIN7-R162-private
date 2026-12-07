import Main7A2.CollabSixQuarticSaturationDisjoint
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.Collab
open Main7A2.AuditGeneralPalette
open Main7A2.AuditSpecial (r46c_generic_exterior_separation r46c_generic_exterior_swap r46c_generic_recolour quartic_pair_ne)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

theorem match_prepare_beta (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    {u z : V} (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.Missing w b ∧ ψ.colour f = b ∧ ψ.colour g = ψ.colour S.legS ∧ ψ.Missing s b := by
  classical
  by_cases hsb : φ.Missing s b
  · exact ⟨φ,hb,hf,hg,hsb⟩
  obtain ⟨p,hp,hpn⟩ := S.low_missing_avoiding S.legS.ne (fanRoot_spoke_iff.mp S.legS).2.symm S.ds φ {φ.colour S.legT} (by simp)
  have hpy : φ.Missing y p := by
    rcases S.colour_cases hc φ hb p with h | h | h | h
    · exact False.elim (hsb (h ▸ hp))
    · exact False.elim (hp S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
    · exact False.elim (hpn (by simp [h]))
    · exact h
  obtain ⟨ψ,hx,_,hs,he,_,hsb',_⟩ :=
    r46c_generic_exterior_swap hc.no_six_colour S.edge S.legS.ne.symm (fanRoot_spoke_iff.mp S.legS).2 φ hb hpy (.inr hp)
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hpy)
  exact ⟨ψ,(hx b).2 hb,(hs f).trans hf,
    (he g (hg.trans_ne hcb) (hg.trans_ne hcp)).trans (hg.trans (he S.legS hcb hcp).symm),hsb'.2 hp⟩

theorem match_prepare_y (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsb : φ.Missing s b) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6, ∃ p,
      ψ.Missing w b ∧ ψ.colour f = b ∧ ψ.colour g = ψ.colour S.legS ∧ ψ.Missing s b ∧
      ψ.Missing y p ∧ ψ.Missing s p := by
  classical
  by_cases he : ∃ p, φ.Missing y p ∧ φ.Missing s p
  · obtain ⟨p,hp,hps⟩ := he
    exact ⟨φ,p,hb,hf,hg,hsb,hp,hps⟩
  let c := φ.colour S.legS
  let d := φ.colour S.legT
  have hsd : φ.Missing s d := by
    obtain ⟨m,hm,hmn⟩ := S.low_missing_avoiding S.legS.ne (fanRoot_spoke_iff.mp S.legS).2.symm S.ds φ {b} (by simp)
    rcases S.colour_cases hc φ hb m with h | h | h | h
    · exact False.elim (hmn (by simp [h]))
    · exact False.elim (hm S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
    · change φ.Missing s (φ.colour S.legT)
      rw [← h]
      exact hm
    · exact False.elim (he ⟨m,h,hm⟩)
  obtain ⟨p,hpz,_⟩ := S.low_missing_avoiding hwz hyz hz φ ∅ (by simp)
  have hp : φ.Missing y p := by
    rcases S.colour_cases hc φ hb p with h | h | h | h
    · exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsb (h ▸ hpz))
    · exact False.elim (hpz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm)))
    · exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsd (by change φ.Missing z (φ.colour S.legT); rw [← h]; exact hpz))
    · exact h
  have hps : ¬ φ.Missing s p := fun h => he ⟨p,hp,h⟩
  have hzd : ¬ φ.Missing z d := fun h => S.match_no_shared_missing hc hwu hwz hyz hz φ hb f g hf hg hsd h
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbd : b ≠ d := fun h => hb S.legT h.symm
  have hcp : c ≠ p := by
    intro h
    apply (mem_filter.mp (S.legS_common hc φ)).2.2
    change φ.Missing y c
    rw [h]
    exact hp
  have hcd : c ≠ d := φ.proper S.legS S.legT S.st
  have hsz : s ≠ z := by
    intro h
    subst z
    exact φ.proper S.legS.symm g.symm hwu
      ((φ.symmetric S.legS.symm).trans (hg.symm.trans (φ.symmetric g.symm).symm))
  have hL := S.common_root_link hc φ hp (S.legT_common hc φ)
  by_cases hr : (φ.twoColour p d).Reachable y s
  · have hsep := φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legS).2.symm hyz hsz
        (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp (S.legT_common hc φ)).2.2)
        (NearOrbit.endpoint_of_present_missing φ hps hsd)
        (NearOrbit.endpoint_of_missing_present φ hpz hzd) hr
    let ψ := φ.kempeSwap p d z
    have hzw : ¬ (φ.twoColour p d).Reachable z w := fun h => hsep (hL.trans h.symm)
    have hzs : ¬ (φ.twoColour p d).Reachable z s := fun h => hsep (hr.trans h.symm)
    have hdt := φ.kempeSwap_colour_of_not_reachable p d S.legT hzw
    have hcs := six_quartic_swap_edge_fixed φ p d z S.legS hcp hcd
    have hg' := six_quartic_swap_edge_fixed φ p d z g (hg.trans_ne hcp) (hg.trans_ne hcd)
    have hf' := (six_quartic_swap_edge_fixed φ p d z f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
    have hb' := missing_swap_fixed_colour φ p d b z w hpb.symm hbd hb
    have hzd' : ψ.Missing z d := (φ.missing_kempeSwap p d d z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hpz)
    exact False.elim (S.match_no_shared_missing hc hwu hwz hyz hz ψ hb' f g hf'
      (hg'.trans (hg.trans hcs.symm))
      ((φ.missing_kempeSwap_of_not_reachable p d d z s hzs).2 hsd) hzd')
  · let ψ := φ.kempeSwap p d s
    have hsw : ¬ (φ.twoColour p d).Reachable s w := fun h => hr (hL.trans h.symm)
    have hcs := six_quartic_swap_edge_fixed φ p d s S.legS hcp hcd
    have hg' := six_quartic_swap_edge_fixed φ p d s g (hg.trans_ne hcp) (hg.trans_ne hcd)
    have hf' := (six_quartic_swap_edge_fixed φ p d s f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
    exact ⟨ψ,p,missing_swap_fixed_colour φ p d b s w hpb.symm hbd hb,hf',
      hg'.trans (hg.trans hcs.symm),missing_swap_fixed_colour φ p d b s s hpb.symm hbd hsb,
      (φ.missing_kempeSwap_of_not_reachable p d p s y (fun h => hr h.symm)).2 hp,
      (φ.missing_kempeSwap p d p s s SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_left]; exact hsd)⟩

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.match_prepare_beta
#print axioms Main7A2.Collab.SixQuarticSaturation.match_prepare_y
