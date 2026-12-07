import Main7A2.AuditFiveSixBothCommonOutsideClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Outside exchanges never change an edge of the common palette. -/
theorem outside_swap_common_edge_fixed (hc : SevenCritical G)
    {x y u v : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {m p : Fin 7} (hm : φ.Missing x m) (hp : φ.Missing y p)
    (z : V) (g : (FanRoot G x y).Adj u v)
    (hg : φ.colour g ∈ commonPresent φ) :
    (φ.kempeSwap m p z).colour g = φ.colour g := by
  have hgm : φ.colour g ≠ m := fun h => (mem_filter.mp hg).2.1 (h.symm ▸ hm)
  have hgp : φ.colour g ≠ p := fun h => (mem_filter.mp hg).2.2 (h.symm ▸ hp)
  by_cases h : (φ.twoColour m p).Reachable z u
  · rw [φ.kempeSwap_colour_of_reachable m p g h,Equiv.swap_apply_of_ne_of_ne hgm hgp]
  · exact φ.kempeSwap_colour_of_not_reachable m p g h

/-- The matching six leaf of any common low leg misses the
opposite common colour. -/
theorem unpaid_common_arm_leaf_missing_other (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : FiveUnpaid G y) : φ.Missing s (φ.colour R.stemT) := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    unpaid_common_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
  have hqa : q ≠ φ.colour R.stemS := by
    intro h
    exact hqs R.stemS.symm ((φ.symmetric R.stemS.symm).trans h.symm)
  have hqx : ¬ φ.Missing x q := by
    intro hmx
    have hcount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hcount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ R.sx R.stemS.ne.symm
      hmx hpy (.inl hqs)
    let ψ := φ.kempeSwap q p s
    have hqout : q ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    have hf' := outside_swap_keeps_outside hc R.edge φ s hqout hpout f hf
    have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ unpaid_six_stem_common hc R φ hu
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s g hgc
    have hs' := φ.kempeSwap_colour_of_not_reachable q p R.stemS hsep
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap q p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqs)
    exact unpaid_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hs'.symm)) hpy' hu hps'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  rw [unpaid_six_common_palette hc R φ hu] at hqR
  simp only [mem_insert,mem_singleton] at hqR
  exact (hqR.resolve_left hqa) ▸ hqs

/-- The opposite six leaf also presents the five-root missing
palette whenever there is a common low leg. -/
theorem unpaid_common_arm_other_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hu : FiveUnpaid G y) :
    ¬ φ.Missing t p := by
  classical
  intro hpt
  let a := φ.colour R.stemS
  let b := φ.colour R.stemT
  have hsb := unpaid_common_arm_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
  have ha := unpaid_six_stem_common hc R φ hu
  have hb := unpaid_six_stem_common hc R.flip φ hu
  have hsep := single_edge_component_separate φ R.stemT hp hpt R.stemS.ne.symm R.st
  let ψ := φ.kempeSwap p b s
  have hR := common_outside_swap_preserve hc R.edge φ hb (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p b f hsep]
    exact hf
  have hs' := φ.kempeSwap_colour_of_not_reachable p b R.stemS hsep
  have hap : a ≠ p := by
    intro h
    have haP : ¬ φ.Missing y a := (mem_filter.mp ha).2.2
    exact haP (h.symm ▸ hp)
  have hab : a ≠ b := φ.proper R.stemS R.stemT R.st
  have hg' : ψ.colour g = a := by
    by_cases hr : (φ.twoColour p b).Reachable s w
    · rw [φ.kempeSwap_colour_of_reachable p b g hr,hg,Equiv.swap_apply_of_ne_of_ne hap hab]
    · rw [φ.kempeSwap_colour_of_not_reachable p b g hr,hg]
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p b p s y hsep).2 hp
  have hps' : ψ.Missing s p :=
    (φ.missing_kempeSwap p b p s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hsb)
  exact unpaid_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans hs'.symm) hpy' hu hps'

/-- Every common low leg forces the two six leaves to miss the
opposite common colours in the same actual table. -/
theorem unpaid_common_arm_other_leaf_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : FiveUnpaid G y) : φ.Missing t (φ.colour R.stemS) := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.dt R.tx R.stemT.ne.symm φ
  have hqt : φ.Missing t q := by
    have h : q ∈ φ.retainedMissing univ t := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    unpaid_common_arm_other_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqt
  have hqb : q ≠ φ.colour R.stemT := by
    intro h
    exact hqt R.stemT.symm ((φ.symmetric R.stemT.symm).trans h.symm)
  have hqx : ¬ φ.Missing x q := by
    intro hmx
    have hcount := φ.degree_add_fanMissing R.edge y
    simp only [R.dy,or_true,ite_true] at hcount
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
    have hpy := (mem_filter.mp hp).2
    obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ R.tx R.stemT.ne.symm
      hmx hpy (.inl hqt)
    let ψ := φ.kempeSwap q p t
    have hqout : q ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
    have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
    have hf' := outside_swap_keeps_outside hc R.edge φ t hqout hpout f hf
    have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ unpaid_six_stem_common hc R φ hu
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t g hgc
    have hs' := φ.kempeSwap_colour_of_not_reachable q p R.stemS hsep
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p t y hsep).2 hpy
    have hpt' : ψ.Missing t p :=
      (φ.missing_kempeSwap q p p t t SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqt)
    exact unpaid_common_arm_other_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hs'.symm)) hpy' hu hpt'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  rw [unpaid_six_common_palette hc R φ hu] at hqR
  simp only [mem_insert,mem_singleton] at hqR
  exact (hqR.resolve_right hqb) ▸ hqt

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.outside_swap_common_edge_fixed
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_leaf_missing_other
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_other_leaf_present_y
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_other_leaf_missing
