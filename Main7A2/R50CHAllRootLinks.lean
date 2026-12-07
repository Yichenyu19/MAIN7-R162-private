import Main7A2.R50CCubicPathProjection
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial.FourSixRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y : V} (R : FourSixRoot G x y)
include R

/-- The second six leaf in a physical H-triangle occupies every
outside root link, including the two colours missing at the six
root. The triangle rule holds in all swapped root tables. -/
theorem r50c_H_triangle_all_root_links (hc : SevenCritical G)
    {t w r : V} (ht : G.degree t = 6) (htx : t ≠ x)
    (hw : G.degree w = 7) (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c m : Fin 7}
    (hcR : c ∈ commonPresent φ) (hr : r = x ∨ r = y) (hm : φ.Missing r m)
    (l : (FanRoot G x y).Adj y t) (f : (FanRoot G x y).Adj y w)
    (g : (FanRoot G x y).Adj w t) :
    (φ.twoColour m c).Reachable t r := by
  classical
  have hmc : m ≠ c := by
    intro h
    rcases hr with rfl | rfl
    · exact (mem_filter.mp hcR).2.1 (h ▸ hm)
    · exact (mem_filter.mp hcR).2.2 (h ▸ hm)
  have hl := R.r47c_triangle_six_retained hc ht htx hw hxw φ hcR l f g
  have htc := R.retained_six_missing hc ht htx φ hcR l hl
  have htm := R.r48c_six_present_other ht htx l.ne.symm φ htc hmc
  by_contra hsep
  let ψ := φ.kempeSwap m c t
  have hR := common_outside_swap_preserve hc R.edge φ hcR hr hm hsep
  have hc' : c ∈ commonPresent ψ := hR.symm ▸ hcR
  have hl' := R.r47c_triangle_six_retained hc ht htx hw hxw ψ hc' l f g
  have htc' := R.retained_six_missing hc ht htx ψ hc' l hl'
  have htm' := (φ.missing_kempeSwap m c c t t SimpleGraph.Reachable.rfl).1 htc'
  rw [Equiv.swap_apply_right] at htm'
  exact htm htm'

end Main7A2.AuditSpecial.FourSixRoot
#print axioms Main7A2.AuditSpecial.FourSixRoot.r50c_H_triangle_all_root_links
