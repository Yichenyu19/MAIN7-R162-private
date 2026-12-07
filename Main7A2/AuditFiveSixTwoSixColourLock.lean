import Main7A2.AuditFiveSixTwoSixOutsideClosed
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every retained low leg is locked to the five root against
each missing colour, once non-common low legs are excluded. -/
theorem unpaid_two_six_leg_link_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) {p : Fin 7} (hp : φ.Missing y p)
    (hu : FiveUnpaid G y) :
    (φ.twoColour p (φ.colour g)).Reachable z y := by
  classical
  by_contra hsep
  let a := φ.colour g
  have ha := unpaid_two_six_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hzw : (φ.twoColour p a).Reachable z w :=
    (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inr (φ.symmetric g.symm)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p a g hzw]
    exact Equiv.swap_apply_right p a
  have h := unpaid_two_six_no_outside_leg hc R hxw hxz hyz hz ψ f g hf' hu
  rw [hR,hg'] at h
  exact (mem_filter.mp h).2.2 hp

/-- An arm using the common six-stem colour forces the six
leaf's unique vacancy to be the opposite common colour. -/
theorem unpaid_two_six_same_arm_leaf_missing_other (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hu : FiveUnpaid G y) :
    ∃ b ∈ commonPresent φ, b ≠ φ.colour R.stemS ∧ φ.Missing s b := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    unpaid_two_six_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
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
    have haR := R.common hc φ hu
    have hf' := outside_swap_keeps_outside hc R.edge φ s hqout hpout f hf
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s g (hg.symm ▸ haR)
    have hl' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s R.stemS haR
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap q p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqs)
    exact unpaid_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hl'.symm)) hpy' hu hps'
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩,hqa,hqs⟩

/-- A retained low arm matching the common six stem also locks
the opposite common vacancy of that six leaf to the five root. -/
theorem unpaid_two_six_same_arm_leaf_link (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {b p : Fin 7} (hb : b ∈ commonPresent φ) (hbs : φ.Missing s b)
    (hp : φ.Missing y p) (hu : FiveUnpaid G y) :
    (φ.twoColour p b).Reachable s y := by
  classical
  by_contra hsep
  let ψ := φ.kempeSwap p b s
  have hR := common_outside_swap_preserve hc R.edge φ hb (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p b f hsep]
    exact hf
  have hstem := φ.kempeSwap_colour_of_not_reachable p b R.stemS hsep
  have hgp : φ.colour g ≠ p := by
    rw [hg]
    exact hp R.stemS
  have hgb : φ.colour g ≠ b := by
    rw [hg]
    intro h
    exact hbs R.stemS.symm ((φ.symmetric R.stemS.symm).trans h)
  have hg' : ψ.colour g = φ.colour g := by
    by_cases hr : (φ.twoColour p b).Reachable s w
    · rw [φ.kempeSwap_colour_of_reachable p b g hr,Equiv.swap_apply_of_ne_of_ne hgp hgb]
    · exact φ.kempeSwap_colour_of_not_reachable p b g hr
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p b p s y hsep).2 hp
  have hps' : ψ.Missing s p :=
    (φ.missing_kempeSwap p b p s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hbs)
  exact unpaid_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans (hg.trans hstem.symm)) hpy' hu hps'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_two_six_leg_link_y
#print axioms Main7A2.AuditSpecial.unpaid_two_six_same_arm_leaf_missing_other
#print axioms Main7A2.AuditSpecial.unpaid_two_six_same_arm_leaf_link
