import Main7A2.AuditR59TwoSixGoodLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem smallFailure_two_six_arm_no_shared_stem_missing (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    (hs : φ.Missing s (φ.colour f)) (hzm : φ.Missing z (φ.colour f))
    (hu : (SmallFiveSupports G y).card ≤ 1) : False := by
  classical
  let m := φ.colour f
  let a := φ.colour R.stemS
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have haR := R.small_common hc φ hu
  have hax := (mem_filter.mp haR).2.1
  have has : ¬ φ.Missing s a := fun h => h R.stemS.symm (φ.symmetric R.stemS.symm)
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hcol)
  have hsz : s ≠ z := by
    intro h
    have hd := R.ds
    rw [h] at hd
    omega
  have hxy := R.small_root_link hc φ hu hm
  have hys : (φ.twoColour m a).Reachable y s :=
    (show (φ.twoColour m a).Adj y s from ⟨R.stemS,.inr rfl⟩).reachable
  have hyw : (φ.twoColour m a).Reachable y w :=
    (show (φ.twoColour m a).Adj y w from ⟨f,.inl rfl⟩).reachable
  have hwz : (φ.twoColour m a).Reachable w z :=
    (show (φ.twoColour m a).Adj w z from ⟨g,.inr hcol⟩).reachable
  exact φ.three_kempe_ends_separate R.sx.symm hxz hsz
    (NearOrbit.endpoint_of_missing_present φ hm hax)
    (NearOrbit.endpoint_of_missing_present φ hs has)
    (NearOrbit.endpoint_of_missing_present φ hzm haz)
    (hxy.trans hys) (hxy.trans (hyw.trans hwz))


private theorem smallFailure_two_six_arm_leaf_vacancy_transfer (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hps : φ.Missing s p)
    (hu : (SmallFiveSupports G y).card ≤ 1) :
    φ.Missing z p ∧ ¬ φ.Missing z (φ.colour f) := by
  classical
  let a := φ.colour R.stemS
  let m := φ.colour f
  have haR := R.small_common hc φ hu
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hpa : p ≠ a := fun h => hpout (h.symm ▸ haR)
  have hmp : m ≠ p := hpy f
  have hma : m ≠ a := by
    intro h
    apply hf
    change m ∈ commonPresent φ
    rw [h]
    exact haR
  have hzs : z ≠ s := by
    intro h
    rw [h,R.ds] at hz
    omega
  have hsep := single_edge_component_separate φ R.stemS hpy hps hyz.symm hzs
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc R.edge φ haR (.inr rfl) hpy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hzw : (φ.twoColour p a).Reachable z w :=
    (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hcol)⟩).reachable
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_reachable p a g hzw,hcol,Equiv.swap_apply_right]
    exact hpout
  have h := five_six_outside_arm_missing_common hc R.edge R.dx R.dy hxw hxz hyz hz ψ f g hf' hg'
  have haz : ψ.Missing z a := h.2 a (hR.symm ▸ haR)
  have hpz := (φ.missing_kempeSwap p a a z z SimpleGraph.Reachable.rfl).1 haz
  rw [Equiv.swap_apply_right] at hpz
  refine ⟨hpz,?_⟩
  intro hmz
  have hmz' : ψ.Missing z m := by
    apply (φ.missing_kempeSwap p a m z z SimpleGraph.Reachable.rfl).2
    rw [Equiv.swap_apply_of_ne_of_ne hmp hma]
    exact hmz
  have hmR := five_six_retained_arm_missing_subset hc R.edge R.dx R.dy hxw hxz hyz
    ψ f g hf' hg' hmz'
  rw [hR] at hmR
  exact hf hmR

/-- A common six leaf must present all colours missing at the
five root if its own stem colour occurs on a retained low arm. -/
theorem smallFailure_two_six_arm_leaf_present_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : (SmallFiveSupports G y).card ≤ 1) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  let m := φ.colour f
  obtain ⟨hpz,hmz⟩ := smallFailure_two_six_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz φ f g hf hcol hpy hps hu
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have hmout : m ∉ commonPresent φ := hf
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have haR := R.small_common hc φ hu
  have ham : a ≠ m := fun h => hmout (h ▸ haR)
  have hap : a ≠ p := fun h => hpout (h ▸ haR)
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm hm hpy (.inr hpz)
  let ψ := φ.kempeSwap m p z
  have hR := common_palette_swap_outside hc R.edge φ z hmout hpout
  have hfcol : ψ.colour f = m := φ.kempeSwap_colour_of_not_reachable m p f hsep
  have hscol : ψ.colour R.stemS = a := φ.kempeSwap_colour_of_not_reachable m p R.stemS hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by rw [hR,hfcol]; exact hf
  have hg' : ψ.colour g = a := by
    by_cases hr : (φ.twoColour m p).Reachable z w
    · rw [φ.kempeSwap_colour_of_reachable m p g hr,hcol]
      exact Equiv.swap_apply_of_ne_of_ne ham hap
    · rw [φ.kempeSwap_colour_of_not_reachable m p g hr,hcol]
  have hzm' : ψ.Missing z m :=
    (φ.missing_kempeSwap m p m z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hpz)
  have hyp' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p z y hsep).2 hpy
  by_cases hr : (φ.twoColour m p).Reachable z s
  · have hsm' : ψ.Missing s m :=
      (φ.missing_kempeSwap m p m z s hr).2
        (by rw [Equiv.swap_apply_left]; exact hps)
    rw [← hfcol] at hsm' hzm'
    exact smallFailure_two_six_arm_no_shared_stem_missing hc R hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hsm' hzm' hu
  · have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap_of_not_reachable m p p z s hr).2 hps
    have h := smallFailure_two_six_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hyp' hps' hu
    exact hmz ((φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).1 h.1
      |> fun h' => by simpa only [Equiv.swap_apply_right] using h')


/-- An outside low arm forces every common six leaf to present
the whole five-root missing palette, including the exceptional
case where the missing colour is the actual leg colour. -/
theorem smallFailure_two_six_outside_leaf_present_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : (SmallFiveSupports G y).card ≤ 1) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  have ha := R.small_common hc φ hu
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
    exact smallFailure_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans has.symm) hy' hu hs'
  · exact hsep (five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
      φ f g hf hg hpy ha hgp)


theorem smallFailure_two_six_outside_leaf_missing_other (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hu : (SmallFiveSupports G y).card ≤ 1) : ∃ q ∈ commonPresent φ, q ≠ φ.colour R.stemS ∧ φ.Missing s q := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    smallFailure_two_six_outside_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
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
    exact smallFailure_two_six_outside_leaf_present_y hc R hxw hxz hyz hz ψ f g hf' hg'
      hpy' hu hps'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  exact ⟨q,hqR,hqa,hqs⟩


/-- In the both-common unpaid branch there is no outside low
leg on a retained stem, including degree-five endpoints. -/
theorem smallFailure_two_six_no_outside_leg (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hu : (SmallFiveSupports G y).card ≤ 1) : φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hg
  obtain ⟨a,ha,_,hta⟩ := smallFailure_two_six_outside_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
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
  have hpT := smallFailure_two_six_outside_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hpy hu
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
  exact smallFailure_two_six_outside_leaf_present_y hc R hxw hxz hyz hz ψ f g hf' hg' hpy' hu hpt'


theorem smallFailure_two_six_leg_link_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) {p : Fin 7} (hp : φ.Missing y p)
    (hu : (SmallFiveSupports G y).card ≤ 1) :
    (φ.twoColour p (φ.colour g)).Reachable z y := by
  classical
  by_contra hsep
  let a := φ.colour g
  have ha := smallFailure_two_six_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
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
  have h := smallFailure_two_six_no_outside_leg hc R hxw hxz hyz hz ψ f g hf' hu
  rw [hR,hg'] at h
  exact (mem_filter.mp h).2.2 hp

/-- An arm using the common six-stem colour forces the six
leaf's unique vacancy to be the opposite common colour. -/
theorem smallFailure_two_six_same_arm_leaf_missing_other (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hu : (SmallFiveSupports G y).card ≤ 1) :
    ∃ b ∈ commonPresent φ, b ≠ φ.colour R.stemS ∧ φ.Missing s b := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    smallFailure_two_six_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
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
    have haR := R.small_common hc φ hu
    have hf' := outside_swap_keeps_outside hc R.edge φ s hqout hpout f hf
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s g (hg.symm ▸ haR)
    have hl' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s R.stemS haR
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap q p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqs)
    exact smallFailure_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hl'.symm)) hpy' hu hps'
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩,hqa,hqs⟩

/-- A retained low arm matching the common six stem also locks
the opposite common vacancy of that six leaf to the five root. -/
theorem smallFailure_two_six_same_arm_leaf_link (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {b p : Fin 7} (hb : b ∈ commonPresent φ) (hbs : φ.Missing s b)
    (hp : φ.Missing y p) (hu : (SmallFiveSupports G y).card ≤ 1) :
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
  exact smallFailure_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans (hg.trans hstem.symm)) hpy' hu hps'


theorem smallFailure_two_six_opposite_leg_no_y_missing (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hd : φ.colour d ≠ φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hpt : φ.Missing t p)
    (hu : (SmallFiveSupports G y).card ≤ 1) : False := by
  classical
  obtain ⟨b,hb,hba,hbs⟩ := smallFailure_two_six_same_arm_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
  have hdR := smallFailure_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have haR := R.small_common hc φ hu
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  have h1 : ((commonPresent φ).erase (φ.colour R.stemS)).card ≤ 1 := by
    rw [card_erase_of_mem haR]
    omega
  have hdb : φ.colour d = b := card_le_one.mp h1 _ (mem_erase.mpr ⟨hd,hdR⟩) _ (mem_erase.mpr ⟨hba,hb⟩)
  have hsp : ¬ φ.Missing s p := smallFailure_two_six_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have hsL := smallFailure_two_six_same_arm_leaf_link hc R hxw hxz hyz hz φ f g hf hg hb hbs hp hu
  have htL := smallFailure_two_six_leg_link_y hc R hxu hxt hyt ht φ j d hj hp hu
  rw [hdb] at htL
  have hst : s ≠ t := by intro h; have hs := R.ds; rw [h] at hs; omega
  exact φ.three_kempe_ends_separate R.stemS.ne hyt hst
    (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp hb).2.2)
    (NearOrbit.endpoint_of_present_missing φ hsp hbs)
    (NearOrbit.endpoint_of_missing_present φ hpt (fun h => h d.symm ((φ.symmetric d.symm).trans hdb)))
    hsL.symm htL.symm

/-- The two common colours cannot coexist as low-leg colours
on retained stems in an unpaid three-full/two-six fan. -/
theorem smallFailure_two_six_opposite_leg_impossible (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hg : φ.colour g = φ.colour R.stemS)
    (hd : φ.colour d ≠ φ.colour R.stemS)
    (hu : (SmallFiveSupports G y).card ≤ 1) : False := by
  classical
  have haR := R.small_common hc φ hu
  have hdR := smallFailure_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have hpalette : commonPresent φ = {φ.colour R.stemS,φ.colour d} := by
    have hcard := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hcard
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact haR
      · rw [h]; exact hdR
    · rw [card_pair hd.symm]; omega
  have htcount := φ.degree_add_fanMissing R.edge t
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at htcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour R.stemS} : Finset (Fin 7)).card <
      (φ.retainedMissing univ t).card by simp; omega)
  have hmt := (mem_filter.mp hm).2
  have hmout : m ∉ commonPresent φ := by
    rw [hpalette]
    simp only [mem_insert,mem_singleton]
    intro h
    rcases h with h | h
    · exact hmn (by simp [h])
    · exact hmt d.symm ((φ.symmetric d.symm).trans h.symm)
  have hmy : ¬ φ.Missing y m := fun h =>
    smallFailure_two_six_opposite_leg_no_y_missing hc R hxw hxu hxz hxt hyz hyt hz ht
      φ f g j d hf hj hg hd h hmt hu
  have hmx : φ.Missing x m := by
    by_contra h
    exact hmout (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
  have hycount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxt.symm hyt.symm hmx hpy (.inl hmt)
  let ψ := φ.kempeSwap m p t
  have hf' := outside_swap_keeps_outside hc R.edge φ t hmout hpout f hf
  have hj' := outside_swap_keeps_outside hc R.edge φ t hmout hpout j hj
  have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t g (hg.symm ▸ haR)
  have hd' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t d hdR
  have hs' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t R.stemS haR
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap m p p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmt)
  exact smallFailure_two_six_opposite_leg_no_y_missing hc R hxw hxu hxz hxt hyz hyt hz ht
    ψ f g j d hf' hj' (hg'.trans (hg.trans hs'.symm))
    (fun h => hd (hd'.symm.trans (h.trans hs'))) hpy' hpt' hu

/-- Any two physical low arms of retained stems use the same
colour in an unpaid three-full/two-six fan. -/
theorem smallFailure_two_six_retained_legs_same (hc : SevenCritical G)
    {x y s w u z t : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxu : x ≠ u)
    (hxz : x ≠ z) (hxt : x ≠ t) (hyz : y ≠ z) (hyt : y ≠ t)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (j : (FanRoot G x y).Adj y u) (d : (FanRoot G x y).Adj u t)
    (hf : φ.colour f ∉ commonPresent φ) (hj : φ.colour j ∉ commonPresent φ)
    (hu : (SmallFiveSupports G y).card ≤ 1) : φ.colour g = φ.colour d := by
  classical
  by_contra hne
  have hgR := smallFailure_two_six_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
  have hdR := smallFailure_two_six_no_outside_leg hc R hxu hxt hyt ht φ j d hj hu
  have haR := R.small_common hc φ hu
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  have hpal : commonPresent φ = {φ.colour g,φ.colour d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact hgR
      · rw [h]; exact hdR
    · rw [card_pair hne]; omega
  rw [hpal] at haR
  simp only [mem_insert,mem_singleton] at haR
  rcases haR with h | h
  · exact smallFailure_two_six_opposite_leg_impossible hc R hxw hxu hxz hxt hyz hyt hz ht
      φ f g j d hf hj h.symm (fun hh => hne (h.symm.trans hh.symm)) hu
  · exact smallFailure_two_six_opposite_leg_impossible hc R hxu hxw hxt hxz hyt hyz ht hz
      φ j d f g hj hf h.symm (fun hh => hne (hh.trans h)) hu


theorem smallFailure_two_six_retained_support_card (hc : SevenCritical G)
    {x y s w : V} (R : TwoSixPaymentRoot G x y s) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (hu : (SmallFiveSupports G y).card ≤ 1) : (lowHits G w).card ≤ 2 := by
  classical
  let L := (lowHits G w).erase y
  have hL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,haL⟩ := mem_erase.mp ha
    obtain ⟨hby,hbL⟩ := mem_erase.mp hb
    obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 haL
    obtain ⟨eb,db⟩ := (mem_lowHits G w b).1 hbL
    have hxa : x ≠ a := by intro h; rw [← h,R.dx] at da; omega
    have hxb : x ≠ b := by intro h; rw [← h,R.dx] at db; omega
    have ga := fanRoot_adj_of_ne ea hxw.symm f.ne.symm
    have gb := fanRoot_adj_of_ne eb hxw.symm f.ne.symm
    have he := smallFailure_two_six_retained_legs_same hc R hxw hxw hxa hxb hay.symm hby.symm
      da db φ f ga f gb hf hf hu
    by_contra hn
    exact φ.proper ga gb hn he
  have hmem : y ∈ lowHits G w :=
    (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]⟩
  have h := card_erase_add_one hmem
  change L.card + 1 = (lowHits G w).card at h
  omega



theorem five_two_six_two_small (hc : SevenCritical G)
    {x y s : V} (R : TwoSixPaymentRoot G x y s) :
    2 ≤ (SmallFiveSupports G y).card := by
  classical
  by_contra hn
  have hu : (SmallFiveSupports G y).card ≤ 1 := by omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  have hsR := R.small_common hc φ hu
  have hxcount := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hxcount
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (φ.retainedMissing univ x).card by omega)
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hab : b ≠ a := fun h => hbn (by simp [h])
  have hax := (mem_filter.mp ha).2
  have hbx := (mem_filter.mp hb).2
  have hay : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hax h⟩
  have hby : ¬ φ.Missing y b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b hbx h⟩
  obtain ⟨w,f,hfa⟩ := φ.exists_colour_of_not_missing hay
  obtain ⟨u,j,hjb⟩ := φ.exists_colour_of_not_missing hby
  have hwx : w ≠ x := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hux : u ≠ x := by
    intro h
    subst u
    exact (fanRoot_adj_iff.mp j).2 (Sym2.eq_swap (a := y) (b := x))
  have hf : φ.colour f ∉ commonPresent φ := by
    rw [hfa]
    exact fun h => (mem_filter.mp h).2.1 hax
  have hj : φ.colour j ∉ commonPresent φ := by
    rw [hjb]
    exact fun h => (mem_filter.mp h).2.1 hbx
  have hws : w ≠ s := by
    intro h
    subst w
    exact hf hsR
  have hus : u ≠ s := by
    intro h
    subst u
    exact hj hsR
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hab (hjb.symm.trans hfa)
  have allfull := five_two_six_other_full R.edge (fanRoot_adj_iff.mp R.stemS).1 R.dx R.dy R.ds R.sx R.count
  have hw := allfull w (fanRoot_adj_iff.mp f).1 hwx hws
  have hud := allfull u (fanRoot_adj_iff.mp j).1 hux hus
  have hwL := smallFailure_two_six_retained_support_card hc R hwx.symm φ f hf hu
  have huL := smallFailure_two_six_retained_support_card hc R hux.symm φ j hj hu
  have hsub : ({w,u} : Finset V) ⊆ SmallFiveSupports G y := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with h | h
    · subst v
      exact mem_filter.mpr ⟨(mem_fullNeighbours G y w).2 ⟨(fanRoot_adj_iff.mp f).1,hw⟩,hwL⟩
    · subst v
      exact mem_filter.mpr ⟨(mem_fullNeighbours G y u).2 ⟨(fanRoot_adj_iff.mp j).1,hud⟩,huL⟩
  have h := card_le_card hsub
  rw [card_pair hwu] at h
  omega

theorem B_equality_no_two_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y s : V} (hb : b ∈ clmzB G) (R : TwoSixPaymentRoot G x y s) : False := by
  have h := five_two_six_two_small hc R
  have hC := (B_equality_no_C_or_P hc hS hb).1
  have he : SmallFiveSupports G y = GoodFiveSlots G y := by
    ext w
    simp [SmallFiveSupports,GoodFiveSlots,hC]
  rw [he] at h
  have hsig := (B_equality_five_signature hc hS hb R.dy).2
  have hcount := R.count
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_arm_no_shared_stem_missing
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_arm_leaf_present_y
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_outside_leaf_present_y
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_outside_leaf_missing_other
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_no_outside_leg
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_leg_link_y
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_same_arm_leaf_missing_other
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_same_arm_leaf_link
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_opposite_leg_no_y_missing
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_opposite_leg_impossible
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_retained_legs_same
#print axioms Main7A2.AuditSpecial.smallFailure_two_six_retained_support_card
#print axioms Main7A2.AuditSpecial.five_two_six_two_small
#print axioms Main7A2.AuditSpecial.B_equality_no_two_six
