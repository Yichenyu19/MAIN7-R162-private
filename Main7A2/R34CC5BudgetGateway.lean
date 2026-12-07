import Main7A2.R34CQuarticCClosed
import Main7A2.AuditC5TwoThreeGate

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]
open AuditSpecial

theorem r34c_parent_empty (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    parentSet G = ∅ := by
  classical
  have h := hS
  rw [defectSum_eq] at h
  unfold edgeCount vertexCount at h
  have hn := r34c_no_two G hc h
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨x,hx,_⟩ := (mem_parentSet G a).1 ha
  exact hn x hx

theorem r34c_B_empty_of_C (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) : clmzB G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have h := r34c_no_C_of_B G hc hS hy
  rw [h] at hC
  simp at hC

/-- All earlier local payment and special-centre hypotheses of the
C5 budget follow from criticality and the low-excess assumption. -/
theorem r34c_C5_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) :
    24 * ((ActualClean G).card : ℤ) - 6 * ((clmzC G).card : ℤ) +
      12 * ((ActualFiveReceivers G).card : ℤ) ≤ 48 := by
  have h5 := r34c_all_C5 hc hS
  have hA := r34c_parent_empty G hc hS
  have hB := r34c_B_empty_of_C G hc hS hC
  exact C5_budget_of_five_payment hc h5 hA hB hS
    (aggregate_five_payment hc h5 (all_five_payment hc))
    (C5_other_nonneg_of_four_R41 hc hA hB (fun _ hv => four_charge_nonneg hc hv))

theorem r34c_C5_clean_card_range (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) :
    2 ≤ (ActualClean G).card ∧ (ActualClean G).card ≤ 16 := by
  classical
  have h5 := r34c_all_C5 hc hS
  have hbudget := r34c_C5_budget G hc hS hC
  have hclean := C5_clean_slot_budget hc h5
  obtain ⟨y,hy⟩ := hC
  have hr := C5_actual_clean_ge_two hc h5 hy
  have hle : neighboursIn G (ActualClean G) y ≤ ((ActualClean G).card : ℤ) := by
    unfold neighboursIn
    calc
      _ ≤ ∑ _w ∈ ActualClean G, (1 : ℤ) := by
        apply sum_le_sum
        intro w _
        split_ifs <;> omega
      _ = _ := by simp
  omega

end Main7A2
#print axioms Main7A2.r34c_parent_empty
#print axioms Main7A2.r34c_C5_budget
#print axioms Main7A2.r34c_C5_clean_card_range
