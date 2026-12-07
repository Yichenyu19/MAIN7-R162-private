import Main7A2.R47CHSixTwoHop
import Main7A2.AuditR70CubicStrictBudget
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

theorem r48c_six_present_other {v : V} (hv : G.degree v = 6)
    (hvx : v ≠ x) (hvy : v ≠ y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c m : Fin 7} (hc : φ.Missing v c) (hm : m ≠ c) :
    ¬ φ.Missing v m := by
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge hv hvx hvy φ
  intro h
  have h1 : c ∈ φ.retainedMissing univ v := mem_filter.mpr ⟨mem_univ _,hc⟩
  have h2 : m ∈ φ.retainedMissing univ v := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [ha,mem_singleton] at h1 h2
  exact hm (h2.trans h1.symm)

theorem r48c_H_exterior_swap (hc : SevenCritical G)
    {t w a b : V} (ht : G.degree t = 6) (htx : t ≠ x)
    (hw : G.degree w = 7) (hxw : x ≠ w)
    (ha : G.degree a = 6) (hax : a ≠ x) (hay : a ≠ y) (hat : a ≠ t)
    (hb : G.degree b = 6) (hbx : b ≠ x) (hby : b ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y t) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w t) (hac : φ.Missing a c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      c ∈ commonPresent ψ ∧ ¬ ψ.Missing a c ∧
      (¬ φ.Missing b c → ¬ ψ.Missing b c) := by
  classical
  obtain ⟨d,hd⟩ := six_missing_singleton R.edge hb hbx hby φ
  obtain ⟨m,hm,hmn⟩ := quartic_y_missing_avoiding R φ {d} (by simp)
  have hmd : m ≠ d := by simpa using hmn
  have hmc : m ≠ c := fun e => (mem_filter.mp hcR).2.2 (e ▸ hm)
  have hbp : ¬ φ.Missing b m := by
    intro h
    have hh : m ∈ φ.retainedMissing univ b := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hd,mem_singleton] at hh
    exact hmd hh
  have hlt := R.r47c_triangle_six_retained hc ht htx hw hxw φ hcR l f g
  have htc := R.retained_six_missing hc ht htx φ hcR l hlt
  have htL := R.retained_leaf_link hc ht htx φ hcR hm l hlt
  have htp := R.r48c_six_present_other ht htx l.ne.symm φ htc hmc
  have hap := R.r48c_six_present_other ha hax hay φ hac hmc
  have hsep : ¬ (φ.twoColour m c).Reachable a y := by
    intro h
    exact φ.three_kempe_ends_separate l.ne hay.symm hat.symm
      (NearOrbit.endpoint_of_missing_present φ hm (mem_filter.mp hcR).2.2)
      (NearOrbit.endpoint_of_present_missing φ htp htc)
      (NearOrbit.endpoint_of_present_missing φ hap hac)
      htL.symm h.symm
  let ψ := φ.kempeSwap m c a
  have hR := common_outside_swap_preserve hc R.edge φ hcR (.inr rfl) hm hsep
  refine ⟨ψ,hR.symm ▸ hcR,?_,?_⟩
  · intro h
    have hh := (φ.missing_kempeSwap m c c a a SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_right] at hh
    exact hap hh
  · intro hbc hn
    by_cases h : (φ.twoColour m c).Reachable a b
    · have hh := (φ.missing_kempeSwap m c c a b h).1 hn
      rw [Equiv.swap_apply_right] at hh
      exact hbp hh
    · exact hbc ((φ.missing_kempeSwap_of_not_reachable m c c a b h).1 hn)

theorem r48c_H_two_present (hc : SevenCritical G)
    {t w a b : V} (ht : G.degree t = 6) (htx : t ≠ x)
    (hw : G.degree w = 7) (hxw : x ≠ w)
    (ha : G.degree a = 6) (hax : a ≠ x) (hay : a ≠ y) (hat : a ≠ t)
    (hb : G.degree b = 6) (hbx : b ≠ x) (hby : b ≠ y) (hbt : b ≠ t)
    (l : (FanRoot G x y).Adj y t) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w t) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7, ∃ c,
      c ∈ commonPresent ψ ∧ ¬ ψ.Missing a c ∧ ¬ ψ.Missing b c := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨c,hcR⟩ := R.common_singleton hc φ
  have hR : c ∈ commonPresent φ := by rw [hcR]; simp
  have hfirst : ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      c ∈ commonPresent ψ ∧ ¬ ψ.Missing a c := by
    by_cases h : φ.Missing a c
    · obtain ⟨ψ,h1,h2,_⟩ := R.r48c_H_exterior_swap hc ht htx hw hxw
        ha hax hay hat hb hbx hby φ hR l f g h
      exact ⟨ψ,h1,h2⟩
    · exact ⟨φ,hR,h⟩
  obtain ⟨ψ,h1,h2⟩ := hfirst
  by_cases h : ψ.Missing b c
  · obtain ⟨ρ,h3,h4,h5⟩ := R.r48c_H_exterior_swap hc ht htx hw hxw
      hb hbx hby hbt ha hax hay ψ h1 l f g h
    exact ⟨ρ,c,h3,h5 h2,h4⟩
  · exact ⟨ψ,c,h1,h2,h⟩

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r48c_six_present_other
#print axioms Main7A2.AuditSpecial.FourSixRoot.r48c_H_exterior_swap
#print axioms Main7A2.AuditSpecial.FourSixRoot.r48c_H_two_present
