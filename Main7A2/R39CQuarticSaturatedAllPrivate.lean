import Main7A2.R38CQuarticZeroSignatures
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
namespace QuarticSaturation
variable {w y s t : V} (S : QuarticSaturation G w y s t)
include S

/-- A common stem can be made retained by recolouring the corresponding
low leg at the saturated full root. The actual root graph never changes. -/
theorem r39c_common_stem_can_be_retained (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {u : V} (f : (FanRoot G w y).Adj y u)
    (hf : φ.colour f = φ.colour S.legS) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hsy := (fanRoot_spoke_iff.mp S.legS).2
  have hys : y ≠ s := hsy.symm
  have hnormal : ∃ ρ : ProperEdgeColouring (FanRoot G w y) 7,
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
    obtain ⟨hsw,hsy'⟩ := five_six_exterior_outside_swap hc S.edge φ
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
  obtain ⟨ψ,_,hkeep,_,hwc,_⟩ := recolour_edge_exact ρ S.legS hw hs
  have hcol := (hkeep f hfne).trans hfρ
  exact ⟨ψ,fun h => (mem_filter.mp h).2.1 (hcol.symm ▸ hwc)⟩

/-- Each physical stem may be made retained in some genuine root table. -/
theorem r39c_stem_can_be_retained (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G w y) 7)
    {u : V} (f : (FanRoot G w y).Adj y u) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7,
      ψ.colour f ∉ commonPresent ψ := by
  classical
  by_cases h : φ.colour f ∈ commonPresent φ
  · rw [S.common_pair hc φ] at h
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h
    · exact S.r39c_common_stem_can_be_retained hc φ f h
    · exact S.flip.r39c_common_stem_can_be_retained hc φ f h
  · exact ⟨φ,h⟩

end QuarticSaturation

/-- All other full neighbours of a quartic adjacent to a saturated full
vertex are private. No global charge hypothesis. -/
theorem r39c_four_saturated_all_other_private (hc : SevenCritical G)
    {w y : V} (hy : G.degree y = 4) (hw : w ∈ fullNeighbours G y)
    (hsat : 3 ≤ (lowHits G w).card) :
    ∀ u ∈ fullNeighbours G y, u ≠ w → lowHits G u = {y} := by
  classical
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  obtain ⟨s,hs,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset V).card < (lowHits G w).card by simp; omega)
  have hsy : s ≠ y := fun h => hsn (by simp [h])
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,s} : Finset V).card < (lowHits G w).card by rw [card_pair hsy.symm]; omega)
  have hty : t ≠ y := fun h => htn (by simp [h])
  have hts : t ≠ s := fun h => htn (by simp [h])
  obtain ⟨ews,hds⟩ := (mem_lowHits G w s).1 hs
  obtain ⟨ewt,hdt⟩ := (mem_lowHits G w t).1 ht
  let S : QuarticSaturation G w y s t :=
    ⟨eyw.symm,hw7,hy,hds,hdt,hts.symm,
      fanRoot_spoke_iff.mpr ⟨ews,hsy⟩,fanRoot_spoke_iff.mpr ⟨ewt,hty⟩⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour eyw.symm
  intro u hu huw
  obtain ⟨eyu,hu7⟩ := (mem_fullNeighbours G y u).1 hu
  have f := (fanRoot_adj_of_ne eyu.symm huw eyu.ne.symm).symm
  obtain ⟨ψ,hfr⟩ := S.r39c_stem_can_be_retained hc φ f
  by_contra hn
  obtain ⟨z,hzy,euz,hz⟩ := quartic_nonprivate_has_remote hy eyu hn
  have hwz : w ≠ z := by intro h; rw [← h,hw7] at hz; omega
  have g := fanRoot_adj_of_ne euz huw eyu.ne.symm
  exact S.retained_full_no_low_leg hc huw.symm hu7 hwz hzy.symm hz ψ f g hfr

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.QuarticSaturation.r39c_common_stem_can_be_retained
#print axioms Main7A2.AuditSpecial.QuarticSaturation.r39c_stem_can_be_retained
#print axioms Main7A2.AuditSpecial.r39c_four_saturated_all_other_private
