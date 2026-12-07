import Main7A2.AuditR102ResidualPivot
import Main7A2.AuditR102ResidualOutsideArm
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoStrongCommonRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y h q : V} (R : TwoStrongCommonRoot G x y h q)
include R

/-- Any genuine two-strong table has a common-coloured third
full stem. The residual table is constructed using actual edges. -/
theorem third_common (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (l : (FanRoot G x y).Adj y h) :
    φ.colour f ∈ commonPresent φ := by
  classical
  by_contra hf
  have hl : φ.colour l ∈ commonPresent φ := by
    by_contra hn
    exact R.not_both_retained hc φ f l hf hn
  have hfx : φ.Missing x (φ.colour f) := by
    by_contra hn
    exact hf (mem_filter.mpr ⟨mem_univ _,hn,fun h => h f rfl⟩)
  have hcnt := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hcnt
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour f}:Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hax := (mem_filter.mp ha).2
  have haf : a ≠ φ.colour f := fun he => han (by simp [he])
  have hay : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hax h⟩
  obtain ⟨w,ew,haw⟩ := φ.exists_colour_of_not_missing hay
  have hwx : w ≠ x := by
    intro he
    subst w
    exact (fanRoot_adj_iff.mp ew).2 (Sym2.eq_swap (a := y) (b := x))
  have hwh : w ≠ h := by
    intro he
    subst w
    exact (mem_filter.mp hl).2.1 (haw.symm ▸ hax)
  have hwq : w ≠ q := by
    intro he
    subst w
    exact haf haw.symm
  have hC := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hC
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour l}:Finset (Fin 7)).card < (commonPresent φ).card by simp; omega)
  have htl : t ≠ φ.colour l := fun he => htn (by simp [he])
  obtain ⟨v,ev,htv⟩ := φ.exists_colour_of_not_missing (mem_filter.mp ht).2.2
  have hvx : v ≠ x := by
    intro he
    subst v
    exact (fanRoot_adj_iff.mp ev).2 (Sym2.eq_swap (a := y) (b := x))
  have hvh : v ≠ h := by
    intro he
    subst v
    exact htl htv.symm
  have hvq : v ≠ q := by
    intro he
    subst v
    exact hf (htv.symm ▸ ht)
  have hwv : w ≠ v := by
    intro he
    subst v
    exact (mem_filter.mp ht).2.1 ((haw.symm.trans htv) ▸ hax)
  obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms w (fanRoot_adj_iff.mp ew).1 hwx hwh hwq
  obtain ⟨_,u,hux,huy,eu,hu⟩ := R.arms v (fanRoot_adj_iff.mp ev).1 hvx hvh hvq
  let P : ResidualArms G x y h q w v z u :=
    ⟨R,hwx,hvx,hwh,hvh,hwq,hvq,hwv,(fanRoot_adj_iff.mp ew).1,
      (fanRoot_adj_iff.mp ev).1,ez,eu,hzx,hzy,hux,huy,hz,hu⟩
  exact P.residual_impossible hc φ hl (htv.symm ▸ ht)
    (fun hh => (mem_filter.mp hh).2.1 (haw.symm ▸ hax))

theorem fan_form_unconditional (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (l : (FanRoot G x y).Adj y h) :
    φ.colour f ∈ commonPresent φ ∧
    ∃ c ∈ commonPresent φ, φ.Missing h c ∧ c ≠ φ.colour f ∧
      φ.Missing x (φ.colour l) ∧
      ∀ w, G.Adj y w → w ≠ x → w ≠ h → w ≠ q → ∀ z, z ≠ x → z ≠ y →
        G.degree z ≤ 4 → ∀ g : (FanRoot G x y).Adj w z, φ.colour g = φ.colour f := by
  have hf := R.third_common hc φ f l
  exact ⟨hf,R.fan_form hc φ f l hf⟩

end Main7A2.AuditSpecial.TwoStrongCommonRoot
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.third_common
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.fan_form_unconditional
