import Main7A2.R26CBetaArmLink
import Main7A2.AdjacentTriangle

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G P H : SimpleGraph V} {k : ℕ}

/-- Restricting away a known coloured edge frees its exact physical colour
at both ends, by properness, not by assuming an independent colour table. -/
theorem missing_of_restrict_cut (φ : ProperEdgeColouring P k)
    (hHP : H ≤ P) {v w : V} (e : P.Adj v w) (hn : ¬ H.Adj v w) :
    (φ.restrict hHP).Missing v (φ.colour e) := by
  intro z f he
  have hzw : z ≠ w := fun h => hn (h ▸ f)
  exact φ.proper (hHP f) e hzw he

/-- Restoring an edge leaves every vacancy at a physical nonendpoint. -/
theorem restoreEdge_missing_away {v a b : V}
    (φ : ProperEdgeColouring (FanRoot P a b) k) (c q : Fin k)
    (ha : φ.Missing a c) (hb : φ.Missing b c)
    (hva : v ≠ a) (hvb : v ≠ b) (hq : φ.Missing v q) :
    (φ.restoreEdge c ha hb).Missing v q := by
  intro w e he
  let f := fanRoot_adj_of_ne e hva hvb
  exact hq f ((φ.restoreEdge_colour_on_retained c ha hb f).symm.trans he)

theorem missing_swap_fixed_colour (φ : ProperEdgeColouring P k)
    (a b c : Fin k) (r v : V) (hca : c ≠ a) (hcb : c ≠ b)
    (hm : φ.Missing v c) : (φ.kempeSwap a b r).Missing v c := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · apply (φ.missing_kempeSwap a b c r v hr).2
    rwa [Equiv.swap_apply_of_ne_of_ne hca hcb]
  · exact (φ.missing_kempeSwap_of_not_reachable a b c r v hr).2 hm

end Main7A2
#print axioms Main7A2.missing_of_restrict_cut
#print axioms Main7A2.restoreEdge_missing_away
#print axioms Main7A2.missing_swap_fixed_colour
