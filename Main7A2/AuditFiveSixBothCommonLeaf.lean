import Main7A2.AuditFiveSixBothCommonArm
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem common_arm_leaf_vacancy_transfer (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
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
  have haR := unpaid_six_stem_common hc R φ hu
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
theorem unpaid_common_arm_leaf_present_y (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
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
  obtain ⟨hpz,hmz⟩ := common_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz φ f g hf hcol hpy hps hu
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have hmout : m ∉ commonPresent φ := hf
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have haR := unpaid_six_stem_common hc R φ hu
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
    exact unpaid_common_arm_no_shared_stem_missing hc R hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hsm' hzm' hu
  · have hps' : ψ.Missing s p :=
      (φ.missing_kempeSwap_of_not_reachable m p p z s hr).2 hps
    have h := common_arm_leaf_vacancy_transfer hc R hxw hxz hyz hz ψ f g hf'
      (hg'.trans hscol.symm) hyp' hps' hu
    exact hmz ((φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl).1 h.1
      |> fun h' => by simpa only [Equiv.swap_apply_right] using h')

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_leaf_present_y
