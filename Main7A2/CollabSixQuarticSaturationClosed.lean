import Main7A2.CollabSixQuarticSaturationTerminal
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.Collab
open Main7A2.AuditGeneralPalette
open Main7A2.AuditSpecial (r46c_generic_exterior_separation r46c_generic_recolour quartic_pair_ne)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixQuarticSaturation
variable {w y s t : V} (S : SixQuarticSaturation G w y s t)
include S

/-- A common stem can be made retained by recolouring the corresponding
low leg at the saturated full root. The actual root graph never changes. -/
theorem r39c_common_stem_can_be_retained (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} (f : (FanRoot G w y).Adj y u)
    (hf : φ.colour f = φ.colour S.legS) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hys : y ≠ s := hsy.symm
  have hnormal : ∃ ρ : ProperEdgeColouring (FanRoot G w y) 6,
      ρ.Missing w b ∧ ρ.Missing s b ∧ ρ.colour f = ρ.colour S.legS := by
    by_cases hsb : φ.Missing s b
    · exact ⟨φ,hwb,hsb,hf⟩
    obtain ⟨p,hps,hpn⟩ := S.low_missing_avoiding S.legS.ne hys S.ds φ
      {φ.colour S.legT} (by simp)
    have hpy : φ.Missing y p := by
      rcases S.colour_cases hc φ hwb p with h | h | h | h
      · exact False.elim (hsb (h ▸ hps))
      · exact False.elim (hps S.legS.symm ((φ.symmetric S.legS.symm).trans h.symm))
      · exact False.elim (hpn (by simp [h]))
      · exact h
    obtain ⟨hsw,hsy'⟩ := r46c_generic_exterior_separation hc.no_six_colour S.edge φ
      S.legS.ne.symm hsy hwb hpy (.inr hps)
    let ρ := φ.kempeSwap b p s
    have hwb' : ρ.Missing w b :=
      (φ.missing_kempeSwap_of_not_reachable b p b s w hsw).2 hwb
    have hsb' : ρ.Missing s b :=
      (φ.missing_kempeSwap b p b s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hps)
    have hf' : ρ.colour f = φ.colour f :=
      φ.kempeSwap_colour_of_not_reachable b p f hsy'
    have hleg' : ρ.colour S.legS = φ.colour S.legS :=
      φ.kempeSwap_colour_of_not_reachable b p S.legS hsw
    exact ⟨ρ,hwb',hsb',hf'.trans (hf.trans hleg'.symm)⟩
  obtain ⟨ρ,hw,hs,hfρ⟩ := hnormal
  have hfne := quartic_pair_ne S.edge.ne.symm hys (v := u)
  obtain ⟨ψ,_,hkeep,_,hwc,_⟩ := r46c_generic_recolour ρ S.legS hw hs
  have hcol := (hkeep f hfne).trans hfρ
  exact ⟨ψ,fun h => (mem_filter.mp h).2.1 (hcol.symm ▸ hwc)⟩

/-- Each physical stem may be made retained in some genuine root table. -/
theorem r39c_stem_can_be_retained (hc : SixCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 6)
    {u : V} (f : (FanRoot G w y).Adj y u) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 6,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  by_cases h : φ.colour f ∈ commonPresent φ
  · rw [S.common_pair hc φ] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h
    · exact S.r39c_common_stem_can_be_retained hc φ f h
    · exact S.flip.r39c_common_stem_can_be_retained hc φ f h
  · exact ⟨φ,h⟩

end SixQuarticSaturation

/-- All other full neighbours of a quartic with a saturated full
support have no other neighbour of degree at most four. -/
theorem six_quartic_saturated_private (hc : SixCritical G)
    {w y s t u z : V} (S : SixQuarticSaturation G w y s t)
    (eyu : G.Adj y u) (hu : G.degree u = 6) (huw : u ≠ w)
    (euz : G.Adj u z) (hzy : z ≠ y) (hz : G.degree z ≤ 4) : False := by
  classical
  have hwz : w ≠ z := by intro h; rw [← h,S.dw] at hz; omega
  obtain ⟨φ⟩ := hc.edge_deletion_six_colour S.edge
  have f : (FanRoot G w y).Adj y u :=
    (fanRoot_adj_of_ne eyu.symm huw eyu.ne.symm).symm
  have g : (FanRoot G w y).Adj u z := fanRoot_adj_of_ne euz huw eyu.ne.symm
  obtain ⟨ψ,hfr⟩ := S.r39c_stem_can_be_retained hc φ f
  exact S.retained_full_no_low_leg hc huw.symm hu hwz hzy.symm hz ψ f g hfr

end Main7A2.Collab
#print axioms Main7A2.Collab.SixQuarticSaturation.r39c_stem_can_be_retained
#print axioms Main7A2.Collab.six_quartic_saturated_private
