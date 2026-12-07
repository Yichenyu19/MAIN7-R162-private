import Main7A2.R36COwnerUniqueness
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r36c_CubicSpecialUnique (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    CubicSpecialUnique G := by
  classical
  intro x hx
  rw [r35c_neighboursIn_card]
  have h : ((clmzC G).filter (G.Adj x)).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy u hu
    obtain ⟨hyC,hxy⟩ := mem_filter.mp hy
    obtain ⟨huC,hxu⟩ := mem_filter.mp hu
    have hy7 := ((mem_clmzC G y).1 hyC).1
    have hu7 := ((mem_clmzC G u).1 huC).1
    obtain ⟨a,s,ha,hs,hay,hys⟩ := r34c_all_C5 hc hS y hyC
    obtain ⟨b,t,hb,ht,hbu,hut⟩ := r34c_all_C5 hc hS u huC
    by_contra hn
    exact r36c_no_two_C5_centres hc hx hy7 hu7 hs ht hxy hxu hys hut hn
  exact_mod_cast h

theorem r36c_C5_terminal_closed (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    let k := (clmzC G).card
    let z := (ActualClean G).card
    let p := (ActualFiveReceivers G).card
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 6 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ (degreeClass G 3).card = 4) :=
  r35c_C5_terminal_of_owner G hc hS hC (r36c_CubicSpecialUnique G hc hS)

theorem r36c_no_four_clean (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    (ActualClean G).card ≠ 4 := by
  have h := r36c_C5_terminal_closed G hc hS hC
  dsimp only at h
  rcases h with h | h <;> omega

end Main7A2
#print axioms Main7A2.r36c_CubicSpecialUnique
#print axioms Main7A2.r36c_C5_terminal_closed
#print axioms Main7A2.r36c_no_four_clean
