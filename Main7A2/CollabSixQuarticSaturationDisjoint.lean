import Main7A2.CollabSixQuarticSaturationMatch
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

theorem other_endpoint_separated (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {p : Fin 6}
    (hp : φ.Missing y p) (htp : φ.Missing t p) {v : V}
    (hyv : y ≠ v) (htv : t ≠ v)
    (hv : φ.Missing v (φ.colour S.legT)) :
    ¬ (φ.twoColour p (φ.colour S.legT)).Reachable y v := by
  classical
  intro h
  by_cases hvp : φ.Missing v p
  · exact hyv (NearOrbit.isolated_of_two_missing φ hvp hv h.symm)
  · have hL := (S.common_root_link hc φ hp (S.legT_common hc φ)).trans
        (show (φ.twoColour p (φ.colour S.legT)).Adj w t from ⟨S.legT,.inr rfl⟩).reachable
    exact φ.three_kempe_ends_separate (fanRoot_spoke_iff.mp S.legT).2.symm hyv htv
      (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp (S.legT_common hc φ)).2.2)
      (NearOrbit.endpoint_of_missing_present φ htp (fun h' => h' S.legT.symm (φ.symmetric S.legT.symm)))
      (NearOrbit.endpoint_of_present_missing φ hvp hv) hL h

theorem match_no_shared_other_prepared (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b p : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsd : φ.Missing s (φ.colour S.legT)) (hzd : φ.Missing z (φ.colour S.legT))
    (hp : φ.Missing y p) (htp : φ.Missing t p) : False := by
  classical
  let d := φ.colour S.legT
  have htz : t ≠ z := by
    intro h
    subst z
    exact hzd S.legT.symm (φ.symmetric S.legT.symm)
  have hys := (fanRoot_spoke_iff.mp S.legS).2.symm
  have hsepS := S.other_endpoint_separated hc φ hp htp hys S.st.symm hsd
  have hsepZ := S.other_endpoint_separated hc φ hp htp hyz htz hzd
  have hpb : p ≠ b := fun h => hc.no_six_colour ⟨φ.restoreEdge b hb (h ▸ hp)⟩
  have hbd : b ≠ d := fun h => hb S.legT h.symm
  have hcd : φ.colour S.legS ≠ d := φ.proper S.legS S.legT S.st
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  let ψ := φ.kempeSwap p d y
  have hb' := missing_swap_fixed_colour φ p d b y w hpb.symm hbd hb
  have hf' := (six_quartic_swap_edge_fixed φ p d y f (hf.trans_ne hpb.symm) (hf.trans_ne hbd)).trans hf
  have hg' := six_quartic_swap_edge_fixed φ p d y g (hg.trans_ne hcp) (hg.trans_ne hcd)
  have hs' := six_quartic_swap_edge_fixed φ p d y S.legS hcp hcd
  have hdy : ψ.Missing y d := (φ.missing_kempeSwap p d d y y SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hp)
  exact S.match_no_shared_y hc hwu hwz hyz hz ψ hb' f g hf' (hg'.trans (hg.trans hs'.symm)) hdy
    ((φ.missing_kempeSwap_of_not_reachable p d d y s hsepS).2 hsd)
    ((φ.missing_kempeSwap_of_not_reachable p d d y z hsepZ).2 hzd)

theorem match_no_shared_other (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsd : φ.Missing s (φ.colour S.legT)) (hzd : φ.Missing z (φ.colour S.legT)) : False := by
  classical
  by_cases he : ∃ p, φ.Missing y p ∧ φ.Missing t p
  · obtain ⟨p,hp,htp⟩ := he
    exact S.match_no_shared_other_prepared hc hwu hwz hyz hz φ hb f g hf hg hsd hzd hp htp
  obtain ⟨m,hm,hmn⟩ := S.low_missing_avoiding S.legT.ne (fanRoot_spoke_iff.mp S.legT).2.symm S.dt φ {φ.colour S.legS} (by simp)
  have htb : φ.Missing t b := by
    rcases S.colour_cases hc φ hb m with h | h | h | h
    · exact h ▸ hm
    · exact False.elim (hmn (by simp [h]))
    · exact False.elim (hm S.legT.symm ((φ.symmetric S.legT.symm).trans h.symm))
    · exact False.elim (he ⟨m,h,hm⟩)
  obtain ⟨p,hp,_⟩ := S.y_missing_avoiding φ ∅ (by simp)
  obtain ⟨ψ,hx,hy,hstar,he',hm',_,htp⟩ :=
    r46c_generic_exterior_swap hc.no_six_colour S.edge S.legT.ne.symm (fanRoot_spoke_iff.mp S.legT).2 φ hb hp (.inl htb)
  have hcb : φ.colour S.legS ≠ b := hb S.legS
  have hdb : φ.colour S.legT ≠ b := hb S.legT
  have hcp : φ.colour S.legS ≠ p := fun h => (mem_filter.mp (S.legS_common hc φ)).2.2 (h.symm ▸ hp)
  have hdp : φ.colour S.legT ≠ p := fun h => (mem_filter.mp (S.legT_common hc φ)).2.2 (h.symm ▸ hp)
  have hcs := he' S.legS hcb hcp
  have hds := he' S.legT hdb hdp
  exact S.match_no_shared_other_prepared hc hwu hwz hyz hz ψ ((hx b).2 hb) f g
    ((hstar f).trans hf) ((he' g (hg.trans_ne hcb) (hg.trans_ne hcp)).trans (hg.trans hcs.symm))
    (hds.symm ▸ hm' hdb hdp hsd) (hds.symm ▸ hm' hdb hdp hzd) ((hy p).2 hp) (htp.2 htb)

theorem match_no_shared_missing (hc : SixCritical G)
    {u z : V} (hwu : w ≠ u) (hwz : w ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 4)
    (φ : ProperEdgeColouring (FanRoot G w y) 6) {b m : Fin 6}
    (hb : φ.Missing w b)
    (f : (FanRoot G w y).Adj y u) (g : (FanRoot G w y).Adj u z)
    (hf : φ.colour f = b) (hg : φ.colour g = φ.colour S.legS)
    (hsm : φ.Missing s m) (hzm : φ.Missing z m) : False := by
  rcases S.colour_cases hc φ hb m with h | h | h | h
  · exact S.match_no_shared_beta hc hwu hwz hyz hz φ hb f g hf hg (h ▸ hsm) (h ▸ hzm)
  · exact hsm S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm)
  · exact S.match_no_shared_other hc hwu hwz hyz hz φ hb f g hf hg (h ▸ hsm) (h ▸ hzm)
  · exact S.match_no_shared_y hc hwu hwz hyz hz φ hb f g hf hg h hsm hzm

end SixQuarticSaturation
end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.match_no_shared_missing
