import Main7A2.AuditFiveSixProtectedClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t}

namespace TwoSixTable

/-- The two-retained-six branch of the actual five-payment
obligation is closed, with no global charge or receiver premise. -/
theorem five_payment (T : TwoSixTable R) (hc : SevenCritical G) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v ev hv
    have hne : x ≠ v := by
      intro h
      have hx := R.dx
      rw [h,hv] at hx
      omega
    have h := tight_other_neighbours_full G hc ev (by rw [R.dy,hv]) R.edge.symm hne
    have hx := R.dx
    omega
  have hfull := five_full_count_ge_two_R41 hc R.dy
  apply five_payment_of_good_capacity hc R.dy h4 (fullNeighbours G y) (subset_refl _)
  · intro w hw
    obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [h,R.dx] at hw7; omega
    have f := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
    have hL := T.support_private hc f hw7
    refine ⟨by simp [hL],?_⟩
    exact five_receiver_not_C (show FiveReceiver G w from ⟨hw7,y,R.dy,hL⟩)
  · omega

end TwoSixTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.TwoSixTable.five_payment
