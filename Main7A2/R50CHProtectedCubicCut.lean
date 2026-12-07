import Main7A2.R50CHAllRootLinks
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

/-- In H geometry the cubic endpoint can never be reached by two
retained edges from the six-root side. The last cubic edge is forced
common by projection, then its colour can be changed by a protected
exchange away from the locked second-six/root path. -/
theorem r50c_H_no_retained_cubic_arm (hc : SevenCritical G)
    {t b u w z : V} (ht : G.degree t = 6) (htx : t ≠ x)
    (hb : G.degree b = 7) (hxb : x ≠ b)
    (hyu : y ≠ u) (hxw : x ≠ w) (hyw : y ≠ w)
    (hxz : x ≠ z) (hyz : y ≠ z) (huz : u ≠ z) (hz : G.degree z = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (l : (FanRoot G x y).Adj y t) (a : (FanRoot G x y).Adj y b)
    (d : (FanRoot G x y).Adj b t)
    (f : (FanRoot G x y).Adj x u) (g : (FanRoot G x y).Adj u w)
    (j : (FanRoot G x y).Adj w z) (hf : φ.colour f ≠ c) :
    φ.colour g = c := by
  classical
  by_contra hg
  have hj := R.r50c_cubic_path_leg_common hc hyu hxw hyw hxz hyz huz hz φ hcR f g j hf hg
  obtain ⟨m,hmz,hmf,hmg⟩ := r46c_four_low_vacancy_avoid_two R.edge hxz hyz (by omega)
    φ (φ.colour f) (φ.colour g)
  have hmc : m ≠ c := fun h => hmz j.symm ((φ.symmetric j.symm).trans (hj.trans h.symm))
  obtain ⟨r,hr,hm⟩ : ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m := by
    rcases R.coverage hc φ hcR hmc with h | h
    · exact ⟨x,.inl rfl,h⟩
    · exact ⟨y,.inr rfl,h⟩
  have hl := R.r47c_triangle_six_retained hc ht htx hb hxb φ hcR l a d
  have htc := R.retained_six_missing hc ht htx φ hcR l hl
  have htm := R.r48c_six_present_other ht htx l.ne.symm φ htc hmc
  have hrC : ¬ φ.Missing r c := by
    rcases hr with rfl | rfl
    · exact (mem_filter.mp hcR).2.1
    · exact (mem_filter.mp hcR).2.2
  have hrt : r ≠ t := by
    rcases hr with rfl | rfl
    · exact htx.symm
    · exact l.ne
  have hrz : r ≠ z := hr.elim (fun h => h ▸ hxz) (fun h => h ▸ hyz)
  have htz : t ≠ z := by intro h; rw [h,hz] at ht; omega
  have htL := R.r50c_H_triangle_all_root_links hc ht htx hb hxb φ hcR hr hm l a d
  have hsep : ¬ (φ.twoColour m c).Reachable z r := by
    intro h
    exact φ.three_kempe_ends_separate hrt hrz htz
      (NearOrbit.endpoint_of_missing_present φ hm hrC)
      (NearOrbit.endpoint_of_present_missing φ htm htc)
      (NearOrbit.endpoint_of_missing_present φ hmz (fun h => h j.symm ((φ.symmetric j.symm).trans hj)))
      htL.symm h.symm
  let ψ := φ.kempeSwap m c z
  have hR := common_outside_swap_preserve hc R.edge φ hcR hr hm hsep
  have hc' : c ∈ commonPresent ψ := hR.symm ▸ hcR
  have keep {v a : V} (ed : (FanRoot G x y).Adj v a)
      (hm : φ.colour ed ≠ m) (hc : φ.colour ed ≠ c) :
      ψ.colour ed = φ.colour ed := by
    by_cases h : (φ.twoColour m c).Reachable z v
    · rw [φ.kempeSwap_colour_of_reachable m c ed h,Equiv.swap_apply_of_ne_of_ne hm hc]
    · exact φ.kempeSwap_colour_of_not_reachable m c ed h
  have hzw : (φ.twoColour m c).Reachable z w :=
    (show (φ.twoColour m c).Adj z w from ⟨j.symm,.inr ((φ.symmetric j.symm).trans hj)⟩).reachable
  have hj' : ψ.colour j = m := by
    rw [φ.kempeSwap_colour_of_reachable m c j hzw,hj,Equiv.swap_apply_right]
  have hbad := R.r50c_cubic_path_leg_common hc hyu hxw hyw hxz hyz huz hz ψ hc' f g j
    ((keep f hmf.symm hf).trans_ne hf) ((keep g hmg.symm hg).trans_ne hg)
  exact hmc (hj'.symm.trans hbad)

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r50c_H_no_retained_cubic_arm
