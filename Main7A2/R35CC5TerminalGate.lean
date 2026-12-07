import Main7A2.R35CJointReceiverActual
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Each C centre has exactly one cubic owner at low excess.
The reverse multiplicity is deliberately not assumed here. -/
theorem r35c_C_cubic_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : y ∈ clmzC G) : neighboursIn G (degreeClass G 3) y = 1 := by
  classical
  obtain ⟨hy7,x,z,hxz,e,hx,_,_⟩ := (mem_clmzC G y).1 hy
  have hle := r35c_private_cubic_incidence G hc hS y hy7
  have hm : x ∈ (degreeClass G 3).filter (G.Adj y) :=
    mem_filter.mpr ⟨(mem_degreeClass G x 3).2 hx,e⟩
  have hp := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj y)).Nonempty from ⟨x,hm⟩)
  rw [r35c_neighboursIn_card] at hle ⊢
  omega

def CubicSpecialUnique : Prop :=
  ∀ x, G.degree x = 3 → neighboursIn G (clmzC G) x ≤ 1

theorem r35c_C_count_le_cubics (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (howner : CubicSpecialUnique G) : (clmzC G).card ≤ (degreeClass G 3).card := by
  classical
  have hl : edgesBetween G (clmzC G) (degreeClass G 3) = ((clmzC G).card : ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl (fun y hy => r35c_C_cubic_incidence G hc hS hy)]
    simp
  have hr : edgesBetween G (degreeClass G 3) (clmzC G) ≤ ((degreeClass G 3).card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ _x ∈ degreeClass G 3, (1:ℤ) := sum_le_sum
        (fun x hx => howner x ((mem_degreeClass G x 3).1 hx))
      _ = _ := by simp
  rw [edgesBetween_comm G (clmzC G) (degreeClass G 3)] at hl
  omega

theorem r35c_two_clean_owner_unique (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2) :
    CubicSpecialUnique G := by
  classical
  intro x hx
  have h := C5_cubic_multiplicity_le_one_of_two_clean hc (r34c_all_C5 hc hS) hz hx
  have he : (clmzC G).filter (G.Adj x) =
      (G.neighborFinset x).filter (fun w => w ∈ clmzC G) := by
    ext w
    simp only [mem_filter,SimpleGraph.mem_neighborFinset]
    tauto
  rw [r35c_neighboursIn_card,he]
  exact_mod_cast h

/-- The remaining exact two/three-clean gate needs only the reverse
cubic-owner uniqueness contract, not a receiver or payment contract. -/
theorem r35c_C5_terminal_of_owner (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (howner : CubicSpecialUnique G) :
    let k := (clmzC G).card
    let z := (ActualClean G).card
    let p := (ActualFiveReceivers G).card
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 6 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ (degreeClass G 3).card = 4) := by
  classical
  dsimp only
  have hbudget := r34c_C5_budget G hc hS hC
  have hslots := r35c_C5_joint_actual G hc hS hC
  have howner' := r35c_C_count_le_cubics G hc hS howner
  have hz := r35c_C5_clean_card_range G hc hS hC
  have hk := card_pos.mpr hC
  have hcslot := C5_clean_slot_budget hc (r34c_all_C5 hc hS)
  obtain ⟨y,hy⟩ := hC
  have hr := C5_actual_receivers_ge_three hc (r34c_all_C5 hc hS) hy
  have hle : neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y ≤
      ((ActualClean G).card : ℤ) + ((ActualFiveReceivers G).card : ℤ) := by
    rw [r35c_neighboursIn_card]
    have h := card_filter_le (ActualClean G ∪ ActualFiveReceivers G) (G.Adj y)
    have h' := card_union_le (ActualClean G) (ActualFiveReceivers G)
    omega
  by_cases hz2 : (ActualClean G).card = 2
  · exact .inl ⟨hz2,by omega,by omega,by omega,by omega⟩
  · exact .inr ⟨by omega,by omega,by omega,by omega⟩

/-- In the actual two-clean branch the reverse multiplicity follows
from its own already verified local clean bound. -/
theorem r35c_two_clean_terminal (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    2 ≤ (clmzC G).card ∧ (clmzC G).card ≤ 6 ∧
      1 ≤ (ActualFiveReceivers G).card ∧
      2*(ActualFiveReceivers G).card ≤ (clmzC G).card := by
  have h := r35c_C5_terminal_of_owner G hc hS hC (r35c_two_clean_owner_unique G hc hS hz)
  dsimp only at h
  rcases h with h | h
  · exact h.2
  · omega

end Main7A2
#print axioms Main7A2.r35c_C_count_le_cubics
#print axioms Main7A2.r35c_C5_terminal_of_owner
#print axioms Main7A2.r35c_two_clean_terminal
