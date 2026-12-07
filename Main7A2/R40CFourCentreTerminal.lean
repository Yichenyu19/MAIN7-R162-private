import Main7A2.R40CCoupledCapacity
import Main7A2.AuditR64SaturatedFiveClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- R40C + R64: all remaining C5 configurations have exactly
four centres and four cubic vertices, with one or two P receivers. -/
theorem r40c_C5_four_centre_terminal (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    (ActualClean G).card = 2 ∧ (clmzC G).card = 4 ∧
      (degreeClass G 3).card = 4 ∧
      ((ActualFiveReceivers G).card = 1 ∨ (ActualFiveReceivers G).card = 2) := by
  have hz := r39c_C5_only_two_clean G hc hS hC
  have h := r40c_two_clean_final_three_signatures G hc hS hC hz
  dsimp only at h
  rcases h with h | h | h
  · exact False.elim (r64_two_clean_single_P_three_impossible hc hS hz h.1 h.2.1)
  · exact ⟨hz,h.2.1,h.2.2,.inl h.1⟩
  · exact ⟨hz,h.2.1,h.2.2,.inr h.1⟩

end Main7A2
#print axioms Main7A2.r40c_C5_four_centre_terminal
