import Main7A2.AuditC5JointReceiverBudget

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Pure numerical consequence of the physical joint receiver and
net-payment bounds. No assumption of three clean donors per C. -/
theorem C5_budget_arithmetic (k z p g : ℕ)
    (hk : 0 < k) (hz : 2 ≤ z)
    (hp : z = 2 → 1 ≤ p)
    (hclean : 2*k ≤ 7*z)
    (hjoint : 5*k+3*g ≤ 7*z+6*p)
    (hpay : 24*z+12*p ≤ 48+6*k) :
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 7 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ g = 0) := by
  have hzu : z ≤ 3 := by omega
  by_cases he : z = 2
  · exact .inl ⟨he,by have h := hp he; omega,by omega,hp he,by omega⟩
  · exact .inr ⟨by omega,by omega,by omega,by omega⟩

/-- Same actual-graph reduction, retaining the exact private-cubic
receiver/count and aggregate five-charge premises. -/
theorem C5_two_or_three_clean_gate (hc : SevenCritical G)
    (h5 : AllC5 G) (hC : (clmzC G).Nonempty)
    (L : Finset V) (g : ℕ) (hCL : Disjoint (clmzC G) L)
    (hL7 : ∀ y ∈ L, G.degree y = 7)
    (hLrecv : ∀ y ∈ L, 1 ≤ neighboursIn G
      (ActualClean G ∪ ActualFiveReceivers G) y)
    (hLcard : L.card = 2*(clmzC G).card + 3*g)
    (hpay : 24 * ((ActualClean G).card : ℤ) -
       6 * ((clmzC G).card : ℤ) + 12 * ((ActualFiveReceivers G).card : ℤ) ≤ 48) :
    let k := (clmzC G).card
    let z := (ActualClean G).card
    let p := (ActualFiveReceivers G).card
    (z = 2 ∧ 2 ≤ k ∧ k ≤ 7 ∧ 1 ≤ p ∧ 2*p ≤ k) ∨
    (z = 3 ∧ k = 4 ∧ p = 0 ∧ g = 0) := by
  classical
  dsimp only
  have hclean := C5_clean_slot_budget hc h5
  have hjoint := C5_joint_receiver_budget hc h5 L hCL hL7 hLrecv
  obtain ⟨y,hy⟩ := hC
  have hr2 := C5_actual_clean_ge_two hc h5 hy
  have hr3 := C5_actual_receivers_ge_three hc h5 hy
  have hle (S : Finset V) : neighboursIn G S y ≤ (S.card : ℤ) := by
    unfold neighboursIn
    calc
      _ ≤ ∑ _ ∈ S, (1 : ℤ) := by
        apply sum_le_sum
        intro w _
        split_ifs <;> omega
      _ = _ := by simp
  have hZ := hle (ActualClean G)
  have hR := hle (ActualClean G ∪ ActualFiveReceivers G)
  rw [card_union_of_disjoint actual_receiver_disjoint] at hR
  refine C5_budget_arithmetic _ _ _ _ (card_pos.mpr ⟨y,hy⟩)
    (by omega) (fun h => by omega) (by omega) (by omega) (by omega)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_budget_arithmetic
#print axioms Main7A2.AuditSpecial.C5_two_or_three_clean_gate
