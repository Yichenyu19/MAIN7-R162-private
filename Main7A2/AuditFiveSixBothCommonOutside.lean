import Main7A2.AuditFiveSixBothCommonLeaf
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An outside-coloured leg forces its endpoint onto the root
component for every pair consisting of a common colour and a
five-root missing colour different from the leg. -/
theorem five_six_outside_arm_link_y (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p a : Fin 7} (hpy : φ.Missing y p) (ha : a ∈ commonPresent φ)
    (hgp : φ.colour g ≠ p) :
    (φ.twoColour p a).Reachable z y := by
  classical
  by_contra hsep
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc e φ ha (.inr rfl) hpy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hga : φ.colour g ≠ a := fun h => hg (h.symm ▸ ha)
  have hgcol : ψ.colour g = φ.colour g := by
    by_cases hr : (φ.twoColour p a).Reachable z w
    · rw [φ.kempeSwap_colour_of_reachable p a g hr,Equiv.swap_apply_of_ne_of_ne hgp hga]
    · exact φ.kempeSwap_colour_of_not_reachable p a g hr
  have hg' : ψ.colour g ∉ commonPresent ψ := by rw [hR,hgcol]; exact hg
  have haz := (five_six_outside_arm_missing_common hc e hx hy hxw hxz hyz hz φ f g hf hg).2 a ha
  have hpz : ψ.Missing z p :=
    (φ.missing_kempeSwap p a p z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact haz)
  have hpR := five_six_retained_arm_missing_subset hc e hx hy hxw hxz hyz ψ f g hf' hg' hpz
  rw [hR] at hpR
  exact (mem_filter.mp hpR).2.2 hpy

/-- An outside low arm forces every common six leaf to present
the whole five-root missing palette, including the exceptional
case where the missing colour is the actual leg colour. -/
theorem unpaid_outside_arm_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : FiveUnpaid G y) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  have ha := unpaid_six_stem_common hc R φ hu
  have hzs : z ≠ s := by intro h; rw [h,R.ds] at hz; omega
  have hsep := single_edge_component_separate φ R.stemS hpy hps hyz.symm hzs
  by_cases hgp : φ.colour g = p
  · let ψ := φ.kempeSwap p a z
    have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hpy hsep
    have hf' : ψ.colour f ∉ commonPresent ψ := by
      rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
      exact hf
    have has : ψ.colour R.stemS = a :=
      φ.kempeSwap_colour_of_not_reachable p a R.stemS hsep
    have hzw : (φ.twoColour p a).Reachable z w :=
      (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inl ((φ.symmetric g.symm).trans hgp)⟩).reachable
    have hg' : ψ.colour g = a := by
      rw [φ.kempeSwap_colour_of_reachable p a g hzw,hgp,Equiv.swap_apply_left]
    have hsepS : ¬ (φ.twoColour p a).Reachable z s := by
      intro hr
      exact hsep (hr.trans (show (φ.twoColour p a).Adj y s from ⟨R.stemS,.inr rfl⟩).reachable.symm)
    have hy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable p a p z y hsep).2 hpy
    have hs' : ψ.Missing s p :=
      (φ.missing_kempeSwap_of_not_reachable p a p z s hsepS).2 hps
    exact unpaid_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans has.symm) hy' hu hs'
  · exact hsep (five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
      φ f g hf hg hpy ha hgp)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_outside_arm_link_y
#print axioms Main7A2.AuditSpecial.unpaid_outside_arm_leaf_present_y
