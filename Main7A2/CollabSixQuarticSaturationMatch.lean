import Main7A2.CollabSixQuarticSaturationOutside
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

theorem match_no_shared_y (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b p : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hp : φ.Missing y p) (hps : φ.Missing s p) (hpz : φ.Missing z p) : False := by
  classical
  let c := φ.colour S.legS
  have hcR := S.legS_common hc φ
  have hsz : s ≠ z := by
    intro h
    subst z
    exact φ.proper S.legS.symm g.symm hwu
      ((φ.symmetric S.legS.symm).trans (hg.symm.trans (φ.symmetric g.symm).symm))
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbc : b ≠ c := fun h => hb S.legS h.symm
  have hL : (φ.twoColour p c).Reachable y s :=
    (S.common_root_link hc φ hp hcR).trans
      (show (φ.twoColour p c).Adj w s from ⟨S.legS,.inr rfl⟩).reachable
  have hsep := φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legS).2.symm hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_missing_present φ hps (fun h => h S.legS.symm (φ.symmetric S.legS.symm)))
    (NearOrbit.endpoint_of_missing_present φ hpz (fun h => h g.symm ((φ.symmetric g.symm).trans hg))) hL
  have huz : (φ.twoColour p c).Reachable u z :=
    (show (φ.twoColour p c).Adj u z from ⟨g,.inr hg⟩).reachable
  let ψ := φ.kempeSwap p c y
  have hb' := missing_swap_fixed_colour φ p c b y w hpb.symm hbc hb
  have hf' : ψ.colour f = b :=
    (six_quartic_swap_edge_fixed φ p c y f (hf.trans_ne hpb.symm) (hf.trans_ne hbc)).trans hf
  have hg' : ψ.colour g = c :=
    (φ.kempeSwap_colour_of_not_reachable p c g (fun h => hsep (h.trans huz))).trans hg
  have hcy : ψ.Missing y c :=
    (φ.missing_kempeSwap p c c y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hp)
  exact (mem_filter.mp (S.retained_leg_common hc hwu hwz hyz hz ψ f g
    (fun h => (mem_filter.mp h).2.1 (hf'.symm ▸ hb')))).2.2 (hg'.symm ▸ hcy)

theorem match_no_shared_beta (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsb : φ.Missing s b) (hzb : φ.Missing z b) : False := by
  classical
  obtain ⟨p,hp,_⟩ := S.y_missing_avoiding φ ∅ (by simp)
  obtain ⟨hsw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ S.legS.ne.symm
    (fanRoot_spoke_iff.mp S.legS).2 hb hp (.inl hsb)
  obtain ⟨hzw,_⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ hwz.symm hyz.symm hb hp (.inl hzb)
  have hL := φ.reachable_missing_of_uncolourable hc.no_six_colour b p hb hp
  let ψ := φ.kempeSwap b p w
  have hpw : ψ.Missing w p := (φ.missing_kempeSwap b p p w w SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hb)
  have hby : ψ.Missing y b := (φ.missing_kempeSwap b p b w y hL).2
    (by rw [Equiv.swap_apply_left]; exact hp)
  have hfb : ψ.colour f = p := by
    rw [φ.kempeSwap_colour_of_reachable b p f hL,hf,Equiv.swap_apply_left]
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  have hgs := six_quartic_swap_edge_fixed φ b p w g (hg.trans_ne hcb) (hg.trans_ne hcp)
  have hls := six_quartic_swap_edge_fixed φ b p w S.legS hcb hcp
  exact S.match_no_shared_y hc hwu hwz hyz hz ψ hpw f g hfb
    (hgs.trans (hg.trans hls.symm)) hby
    ((φ.missing_kempeSwap_of_not_reachable b p b w s (fun h => hsw h.symm)).2 hsb)
    ((φ.missing_kempeSwap_of_not_reachable b p b w z (fun h => hzw h.symm)).2 hzb)

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.match_no_shared_y
#print axioms Main7A2.Collab.SixQuarticSaturation.match_no_shared_beta
