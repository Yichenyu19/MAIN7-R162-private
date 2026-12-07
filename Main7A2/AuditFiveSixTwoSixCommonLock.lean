import Main7A2.AuditFiveSixTwoSixRetainedPayment
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The entire remaining unpaid three-full/two-six domain is
confined to the common-six-stem branch, in every actual table. -/
theorem unpaid_two_six_common_stem (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s)
    (hcount : 3 ≤ (fullNeighbours G y).card) (hu : FiveUnpaid G y) :
    φ.colour l ∈ commonPresent φ := by
  classical
  by_contra hn
  exact (not_lt_of_ge (five_two_six_retained_payment hc e hx hy hs hsx
    φ l hn hcount)) hu

/-- The sole remaining six stem has a universal physical
cross-root chain lock for every colour missing at the six root. -/
theorem unpaid_two_six_common_root_link (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s)
    (hcount : 3 ≤ (fullNeighbours G y).card) (hu : FiveUnpaid G y)
    {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour l)).Reachable x y := by
  classical
  by_contra hsep
  let a := φ.colour l
  let ψ := φ.kempeSwap m a x
  have hxa : ψ.Missing x a :=
    (φ.missing_kempeSwap m a a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol : ψ.colour l = a :=
    φ.kempeSwap_colour_of_not_reachable m a l hsep
  exact (mem_filter.mp (unpaid_two_six_common_stem hc e hx hy hs hsx
    ψ l hcount hu)).2.1 (hcol.symm ▸ hxa)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_two_six_common_stem
#print axioms Main7A2.AuditSpecial.unpaid_two_six_common_root_link
