import Main7A2.AuditFiveSixTwoSixArmLeaf
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An outside low leg forces the common six leaf to miss the
other common stem, because both outside missing palettes can
be excluded by protected exchanges. -/
theorem unpaid_two_six_outside_leaf_missing_other (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hu : FiveUnpaid G y) : ∃ q ∈ commonPresent φ, q ≠ φ.colour R.stemS ∧ φ.Missing s q := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    unpaid_two_six_outside_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
  have hqa : q ≠ φ.colour R.stemS := by
    intro h
    exact hqs R.stemS.symm ((φ.symmetric R.stemS.symm).trans h.symm)
  have hqx : ¬ φ.Missing x q := by
    intro hmx
    have hcount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hcount
    obtain ⟨p,hp⟩ := card_pos.mp
      (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ R.sx R.stemS.ne.symm
      hmx hpy (.inl hqs)
    let ψ := φ.kempeSwap q p s
    have hqout : q ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    have hf' := outside_swap_keeps_outside hc R.edge φ s hqout hpout f hf
    have hg' := outside_swap_keeps_outside hc R.edge φ s hqout hpout g hg
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap q p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqs)
    exact unpaid_two_six_outside_leaf_present_y hc R hxw hxz hyz hz ψ f g hf' hg'
      hpy' hu hps'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  exact ⟨q,hqR,hqa,hqs⟩


/-- In the both-common unpaid branch there is no outside low
leg on a retained stem, including degree-five endpoints. -/
theorem unpaid_two_six_no_outside_leg (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hu : FiveUnpaid G y) : φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hg
  obtain ⟨a,ha,_,hta⟩ := unpaid_two_six_outside_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
  have hcount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour g} : Finset (Fin 7)).card < (φ.retainedMissing univ y).card by simp; omega)
  have hpy := (mem_filter.mp hp).2
  have hgp : φ.colour g ≠ p := fun h => hpn (by simp [h])
  have hpz : ¬ φ.Missing z p := by
    intro h
    exact (mem_filter.mp (five_six_retained_arm_missing_subset hc R.edge R.dx R.dy hxw hxz hyz
      φ f g hf hg h)).2.2 hpy
  have hpT := unpaid_two_six_outside_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hpy hu
  have haz := (five_six_outside_arm_missing_common hc R.edge R.dx R.dy hxw hxz hyz hz
    φ f g hf hg).2 a ha
  have hzy := five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
    φ f g hf hg hpy ha hgp
  have hzt : z ≠ s := by
    intro h
    rw [h,R.ds] at hz
    omega
  have hsep : ¬ (φ.twoColour p a).Reachable s y := by
    intro h
    exact φ.three_kempe_ends_separate hyz R.stemS.ne hzt
      (NearOrbit.endpoint_of_missing_present φ hpy (mem_filter.mp ha).2.2)
      (NearOrbit.endpoint_of_present_missing φ hpz haz)
      (NearOrbit.endpoint_of_present_missing φ hpT hta) hzy.symm h.symm
  let ψ := φ.kempeSwap p a s
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hpy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hga : φ.colour g ≠ a := fun h => hg (h.symm ▸ ha)
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR]
    by_cases hr : (φ.twoColour p a).Reachable s w
    · rw [φ.kempeSwap_colour_of_reachable p a g hr,Equiv.swap_apply_of_ne_of_ne hgp hga]
      exact hg
    · rw [φ.kempeSwap_colour_of_not_reachable p a g hr]
      exact hg
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p a p s y hsep).2 hpy
  have hpt' : ψ.Missing s p :=
    (φ.missing_kempeSwap p a p s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hta)
  exact unpaid_two_six_outside_leaf_present_y hc R hxw hxz hyz hz ψ f g hf' hg' hpy' hu hpt'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_two_six_outside_leaf_missing_other
#print axioms Main7A2.AuditSpecial.unpaid_two_six_no_outside_leg
