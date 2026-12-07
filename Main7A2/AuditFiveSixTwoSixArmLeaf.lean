import Main7A2.AuditFiveSixTwoSixCommonLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

structure TwoSixPaymentRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y s : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  ds : G.degree s = 6
  sx : s ≠ x
  stemS : (FanRoot G x y).Adj y s
  count : 3 ≤ (fullNeighbours G y).card

namespace TwoSixPaymentRoot
variable {x y s : V} (R : TwoSixPaymentRoot G x y s)
theorem common (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : FiveUnpaid G y) : φ.colour R.stemS ∈ commonPresent φ :=
  unpaid_two_six_common_stem hc R.edge R.dx R.dy R.ds R.sx φ R.stemS R.count hu
theorem root_link (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : FiveUnpaid G y) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour R.stemS)).Reachable x y :=
  unpaid_two_six_common_root_link hc R.edge R.dx R.dy R.ds R.sx φ R.stemS R.count hu hm
end TwoSixPaymentRoot

/-- In the unpaid branch the same outside vacancy cannot occur
at a common six leaf and the low end of its matching-colour arm
when the outside colour is the arm's stem colour. -/
theorem unpaid_two_six_arm_no_shared_stem_missing (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    (hs : φ.Missing s (φ.colour f)) (hzm : φ.Missing z (φ.colour f))
    (hu : FiveUnpaid G y) : False := by
  classical
  let m := φ.colour f
  let a := φ.colour R.stemS
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have haR := R.common hc φ hu
  have hax := (mem_filter.mp haR).2.1
  have has : ¬ φ.Missing s a := fun h => h R.stemS.symm (φ.symmetric R.stemS.symm)
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hcol)
  have hsz : s ≠ z := by
    intro h
    have hd := R.ds
    rw [h] at hd
    omega
  have hxy := R.root_link hc φ hu hm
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


private theorem two_six_arm_leaf_vacancy_transfer (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hps : φ.Missing s p)
    (hu : FiveUnpaid G y) :
    φ.Missing z p ∧ ¬ φ.Missing z (φ.colour f) := by
  classical
  let a := φ.colour R.stemS
  let m := φ.colour f
  have haR := R.common hc φ hu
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
theorem unpaid_two_six_arm_leaf_present_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : FiveUnpaid G y) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  let m := φ.colour f
  obtain ⟨hpz,hmz⟩ := two_six_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz φ f g hf hcol hpy hps hu
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have hmout : m ∉ commonPresent φ := hf
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have haR := R.common hc φ hu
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
    exact unpaid_two_six_arm_no_shared_stem_missing hc R hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hsm' hzm' hu
  · have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap_of_not_reachable m p p z s hr).2 hps
    have h := two_six_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hyp' hps' hu
    exact hmz ((φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).1 h.1
      |> fun h' => by simpa only [Equiv.swap_apply_right] using h')


/-- An outside low arm forces every common six leaf to present
the whole five-root missing palette, including the exceptional
case where the missing colour is the actual leg colour. -/
theorem unpaid_two_six_outside_leaf_present_y (hc : SevenCritical G)
    {x y s w z : V} (R : TwoSixPaymentRoot G x y s)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin 7} (hpy : φ.Missing y p) (hu : FiveUnpaid G y) :
    ¬ φ.Missing s p := by
  classical
  intro hps
  let a := φ.colour R.stemS
  have ha := R.common hc φ hu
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
    exact unpaid_two_six_arm_leaf_present_y hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans has.symm) hy' hu hs'
  · exact hsep (five_six_outside_arm_link_y hc R.edge R.dx R.dy hxw hxz hyz hz
      φ f g hf hg hpy ha hgp)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.TwoSixPaymentRoot.common
#print axioms Main7A2.AuditSpecial.TwoSixPaymentRoot.root_link
#print axioms Main7A2.AuditSpecial.unpaid_two_six_arm_no_shared_stem_missing
#print axioms Main7A2.AuditSpecial.unpaid_two_six_arm_leaf_present_y
#print axioms Main7A2.AuditSpecial.unpaid_two_six_outside_leaf_present_y
