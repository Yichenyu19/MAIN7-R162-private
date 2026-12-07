import Main7A2.AuditR58ThreeSixPrivateLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem noPrivate_common_arm_no_shared_stem_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    (hs : φ.Missing s (φ.colour f)) (hzm : φ.Missing z (φ.colour f))
    (hu : NoPrivateFiveAt G y) : False := by
  classical
  let m := φ.colour f
  let a := φ.colour R.stemS
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have haR := noPrivate_six_stem_common hc R φ hu
  have hax := (mem_filter.mp haR).2.1
  have has : ¬ φ.Missing s a := fun h => h R.stemS.symm (φ.symmetric R.stemS.symm)
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hcol)
  have hsz : s ≠ z := by
    intro h
    have hd := R.ds
    rw [h] at hd
    omega
  have hxy := noPrivate_both_common_root_link hc R φ hu hm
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


private theorem noPrivate_arm_leaf_vacancy_transfer (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hps : φ.Missing s p)
    (hu : NoPrivateFiveAt G y) :
    φ.Missing z p ∧ ¬ φ.Missing z (φ.colour f) := by
  classical
  let a := φ.colour R.stemS
  let m := φ.colour f
  have haR := noPrivate_six_stem_common hc R φ hu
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
theorem noPrivate_common_arm_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : NoPrivateFiveAt G y) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  let m := φ.colour f
  obtain ⟨hpz,hmz⟩ := noPrivate_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz φ f g hf hcol hpy hps hu
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have hmout : m ∉ commonPresent φ := hf
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have haR := noPrivate_six_stem_common hc R φ hu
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
    exact noPrivate_common_arm_no_shared_stem_missing hc R hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hsm' hzm' hu
  · have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap_of_not_reachable m p p z s hr).2 hps
    have h := noPrivate_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hyp' hps' hu
    exact hmz ((φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).1 h.1
      |> fun h' => by simpa only [Equiv.swap_apply_right] using h')


theorem noPrivate_outside_arm_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : NoPrivateFiveAt G y) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  have ha := noPrivate_six_stem_common hc R φ hu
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
    exact noPrivate_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans has.symm) hy' hu hs'
  · exact hsep (five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
      φ f g hf hg hpy ha hgp)


theorem noPrivate_outside_arm_leaf_missing_other (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    (hu : NoPrivateFiveAt G y) : φ.Missing s (φ.colour R.stemT) := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    noPrivate_outside_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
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
    exact noPrivate_outside_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf' hg'
      hpy' hu hps'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  rw [noPrivate_six_common_palette hc R φ hu] at hqR
  simp only [mem_insert,mem_singleton] at hqR
  exact (hqR.resolve_left hqa) ▸ hqs

/-- In the both-common unpaid branch there is no outside low
leg on a retained stem, including degree-five endpoints. -/
theorem noPrivate_both_common_no_outside_leg (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hu : NoPrivateFiveAt G y) : φ.colour g ∈ commonPresent φ := by
  classical
  by_contra hg
  let a := φ.colour R.stemS
  have ha := noPrivate_six_stem_common hc R φ hu
  have hta := noPrivate_outside_arm_leaf_missing_other hc R.flip hxw hxz hyz hz φ f g hf hg hu
  change φ.Missing t a at hta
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
  have hpT := noPrivate_outside_arm_leaf_present_y hc R.flip hxw hxz hyz hz φ f g hf hg hpy hu
  have haz := (five_six_outside_arm_missing_common hc R.edge R.dx R.dy hxw hxz hyz hz
    φ f g hf hg).2 a ha
  have hzy := five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
    φ f g hf hg hpy ha hgp
  have hzt : z ≠ t := by
    intro h
    rw [h,R.dt] at hz
    omega
  have hsep : ¬ (φ.twoColour p a).Reachable t y := by
    intro h
    exact φ.three_kempe_ends_separate hyz R.stemT.ne hzt
      (NearOrbit.endpoint_of_missing_present φ hpy (mem_filter.mp ha).2.2)
      (NearOrbit.endpoint_of_present_missing φ hpz haz)
      (NearOrbit.endpoint_of_present_missing φ hpT hta) hzy.symm h.symm
  let ψ := φ.kempeSwap p a t
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hpy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hga : φ.colour g ≠ a := fun h => hg (h.symm ▸ ha)
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR]
    by_cases hr : (φ.twoColour p a).Reachable t w
    · rw [φ.kempeSwap_colour_of_reachable p a g hr,Equiv.swap_apply_of_ne_of_ne hgp hga]
      exact hg
    · rw [φ.kempeSwap_colour_of_not_reachable p a g hr]
      exact hg
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p a p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap p a p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hta)
  exact noPrivate_outside_arm_leaf_present_y hc R.flip hxw hxz hyz hz ψ f g hf' hg' hpy' hu hpt'


theorem noPrivate_common_arm_leaf_missing_other (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : NoPrivateFiveAt G y) : φ.Missing s (φ.colour R.stemT) := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hqs : φ.Missing s q := by
    have h : q ∈ φ.retainedMissing univ s := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    noPrivate_common_arm_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqs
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
    have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ noPrivate_six_stem_common hc R φ hu
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy s g hgc
    have hs' := φ.kempeSwap_colour_of_not_reachable q p R.stemS hsep
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p s y hsep).2 hpy
    have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap q p p s s SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqs)
    exact noPrivate_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hs'.symm)) hpy' hu hps'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  rw [noPrivate_six_common_palette hc R φ hu] at hqR
  simp only [mem_insert,mem_singleton] at hqR
  exact (hqR.resolve_left hqa) ▸ hqs

/-- The opposite six leaf also presents the five-root missing
palette whenever there is a common low leg. -/
theorem noPrivate_common_arm_other_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hu : NoPrivateFiveAt G y) :
    ¬ φ.Missing t p := by
  classical
  intro hpt
  let a := φ.colour R.stemS
  let b := φ.colour R.stemT
  have hsb := noPrivate_common_arm_leaf_missing_other hc R hxw hxz hyz hz φ f g hf hg hu
  have ha := noPrivate_six_stem_common hc R φ hu
  have hb := noPrivate_six_stem_common hc R.flip φ hu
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
  exact noPrivate_common_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans hs'.symm) hpy' hu hps'

/-- Every common low leg forces the two six leaves to miss the
opposite common colours in the same actual table. -/
theorem noPrivate_common_arm_other_leaf_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : NoPrivateFiveAt G y) : φ.Missing t (φ.colour R.stemS) := by
  classical
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.dt R.tx R.stemT.ne.symm φ
  have hqt : φ.Missing t q := by
    have h : q ∈ φ.retainedMissing univ t := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ φ.Missing y q := fun h =>
    noPrivate_common_arm_other_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg h hu hqt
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
    have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ noPrivate_six_stem_common hc R φ hu
    have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy t g hgc
    have hs' := φ.kempeSwap_colour_of_not_reachable q p R.stemS hsep
    have hpy' : ψ.Missing y p :=
      (φ.missing_kempeSwap_of_not_reachable q p p t y hsep).2 hpy
    have hpt' : ψ.Missing t p :=
      (φ.missing_kempeSwap q p p t t SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hqt)
    exact noPrivate_common_arm_other_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans (hg.trans hs'.symm)) hpy' hu hpt'
  have hqR : q ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
  rw [noPrivate_six_common_palette hc R φ hu] at hqR
  simp only [mem_insert,mem_singleton] at hqR
  exact (hqR.resolve_right hqb) ▸ hqt


theorem noPrivate_common_arm_link_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hu : NoPrivateFiveAt G y) :
    (φ.twoColour p (φ.colour R.stemS)).Reachable z y := by
  classical
  by_contra hsep
  let a := φ.colour R.stemS
  have ha := noPrivate_six_stem_common hc R φ hu
  let ψ := φ.kempeSwap p a z
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hzw : (φ.twoColour p a).Reachable z w :=
    (show (φ.twoColour p a).Adj z w from ⟨g.symm,.inr ((φ.symmetric g.symm).trans hg)⟩).reachable
  have hg' : ψ.colour g = p := by
    rw [φ.kempeSwap_colour_of_reachable p a g hzw,hg,Equiv.swap_apply_right]
  have h := noPrivate_both_common_no_outside_leg hc R hxw hxz hyz hz ψ f g hf' hu
  rw [hR,hg'] at h
  exact (mem_filter.mp h).2.2 hp

/-- A common low leg cannot have any missing colour of the five
root, since its endpoint competes with the opposite six leaf. -/
theorem noPrivate_common_arm_no_shared_y_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hp : φ.Missing y p) (hpz : φ.Missing z p)
    (hu : NoPrivateFiveAt G y) : False := by
  classical
  let a := φ.colour R.stemS
  have ha := noPrivate_six_stem_common hc R φ hu
  have hta := noPrivate_common_arm_other_leaf_missing hc R hxw hxz hyz hz φ f g hf hg hu
  have htp := noPrivate_common_arm_other_leaf_present_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hg)
  have hzy := noPrivate_common_arm_link_y hc R hxw hxz hyz hz φ f g hf hg hp hu
  have hzt : z ≠ t := by intro h; rw [h,R.dt] at hz; omega
  have hsep : ¬ (φ.twoColour p a).Reachable t y := by
    intro hr
    exact φ.three_kempe_ends_separate hyz R.stemT.ne hzt
      (NearOrbit.endpoint_of_missing_present φ hp (mem_filter.mp ha).2.2)
      (NearOrbit.endpoint_of_missing_present φ hpz haz)
      (NearOrbit.endpoint_of_present_missing φ htp hta) hzy.symm hr.symm
  have hsepZ : ¬ (φ.twoColour p a).Reachable t z := fun h => hsep (h.trans hzy)
  let ψ := φ.kempeSwap p a t
  have hR := common_outside_swap_preserve hc R.edge φ ha (.inr rfl) hp hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p a f hsep]
    exact hf
  have hs' := φ.kempeSwap_colour_of_not_reachable p a R.stemS hsep
  have hg' : ψ.colour g = φ.colour R.stemS := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_not_reachable p a g.symm hsepZ,
      ← φ.symmetric g,hg]
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p a p t y hsep).2 hp
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap p a p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hta)
  exact noPrivate_common_arm_other_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans hs'.symm) hpy' hu hpt'

/-- No common-coloured low leg survives in any unpaid three-six
fan: prepare a vacancy of the five root using a protected swap. -/
theorem noPrivate_common_arm_impossible (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g = φ.colour R.stemS)
    (hu : NoPrivateFiveAt G y) : False := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour R.stemT} : Finset (Fin 7)).card <
      (φ.retainedMissing univ z).card by simp; omega)
  have hmz := (mem_filter.mp hm).2
  have hmb : m ≠ φ.colour R.stemT := fun h => hmn (by simp [h])
  have hma : m ≠ φ.colour R.stemS := by
    intro h
    exact hmz g.symm ((φ.symmetric g.symm).trans (hg.trans h.symm))
  have hmy : ¬ φ.Missing y m := fun h =>
    noPrivate_common_arm_no_shared_y_missing hc R hxw hxz hyz hz φ f g hf hg h hmz hu
  have hmx : φ.Missing x m := by
    by_contra h
    have hR : m ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,h,hmy⟩
    rw [noPrivate_six_common_palette hc R φ hu] at hR
    simp only [mem_insert,mem_singleton] at hR
    exact hR.elim hma hmb
  have hycount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  obtain ⟨_,hsep⟩ := five_six_exterior_outside_swap hc R.edge φ hxz.symm hyz.symm
    hmx hpy (.inl hmz)
  let ψ := φ.kempeSwap m p z
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hmx
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hf' := outside_swap_keeps_outside hc R.edge φ z hmout hpout f hf
  have hgc : φ.colour g ∈ commonPresent φ := hg.symm ▸ noPrivate_six_stem_common hc R φ hu
  have hg' := outside_swap_common_edge_fixed hc R.edge φ hmx hpy z g hgc
  have hs' := φ.kempeSwap_colour_of_not_reachable m p R.stemS hsep
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable m p p z y hsep).2 hpy
  have hpz' : ψ.Missing z p :=
    (φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hmz)
  exact noPrivate_common_arm_no_shared_y_missing hc R hxw hxz hyz hz ψ f g hf'
    (hg'.trans (hg.trans hs'.symm)) hpy' hpz' hu

theorem noPrivate_three_six_no_remote_low (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hu : NoPrivateFiveAt G y) : False := by
  classical
  have h := noPrivate_both_common_no_outside_leg hc R hxw hxz hyz hz φ f g hf hu
  rw [noPrivate_six_common_palette hc R φ hu] at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with h | h
  · exact noPrivate_common_arm_impossible hc R hxw hxz hyz hz φ f g hf h hu
  · exact noPrivate_common_arm_impossible hc R.flip hxw hxz hyz hz φ f g hf h hu


theorem three_six_private_exists (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t) :
    ∃ w ∈ fullNeighbours G y, lowHits G w = {y} := by
  classical
  by_contra hn
  have hu : NoPrivateFiveAt G y := fun w hw he => hn ⟨w,hw,he⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  have hfull := five_full_count_ge_two_R41 hc R.dy
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (fullNeighbours G y).card by omega)
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hwx : w ≠ x := by intro h; rw [h,R.dx] at hw7; omega
  have hws : w ≠ s := by intro h; rw [h,R.ds] at hw7; omega
  have hwt : w ≠ t := by intro h; rw [h,R.dt] at hw7; omega
  have f := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
  have hf : φ.colour f ∉ commonPresent φ := by
    rw [noPrivate_six_common_palette hc R φ hu]
    simp only [mem_insert,mem_singleton]
    exact fun h => h.elim (φ.proper f R.stemS hws) (φ.proper f R.stemT hwt)
  apply hu w hw
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hzx : z ≠ x := by intro h; rw [h,R.dx] at hz5; omega
    have g := fanRoot_adj_of_ne ewz.symm hzx hzy
    exact noPrivate_three_six_no_remote_low hc R hwx.symm hzx.symm (Ne.symm hzy)
      hz5 φ f g.symm hf hu
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨eyw.symm,by rw [R.dy]⟩

theorem B_equality_no_three_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y s t : V} (hb : b ∈ clmzB G) (R : TwoSixRoot G x y s t) : False := by
  obtain ⟨w,hw,hL⟩ := three_six_private_exists hc R
  have hP := (B_equality_no_C_or_P hc hS hb).2
  have hmem := (five_receiver_iff_one_on_edge hc R.dy hw).2 (by simp [hL])
  rw [hP] at hmem
  simp at hmem

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_no_shared_stem_missing
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_leaf_present_y
#print axioms Main7A2.AuditSpecial.noPrivate_outside_arm_leaf_present_y
#print axioms Main7A2.AuditSpecial.noPrivate_outside_arm_leaf_missing_other
#print axioms Main7A2.AuditSpecial.noPrivate_both_common_no_outside_leg
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_leaf_missing_other
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_other_leaf_present_y
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_other_leaf_missing
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_link_y
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_no_shared_y_missing
#print axioms Main7A2.AuditSpecial.noPrivate_common_arm_impossible
#print axioms Main7A2.AuditSpecial.noPrivate_three_six_no_remote_low
#print axioms Main7A2.AuditSpecial.three_six_private_exists
#print axioms Main7A2.AuditSpecial.B_equality_no_three_six
