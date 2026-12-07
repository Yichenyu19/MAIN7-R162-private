import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic

open Finset
open scoped BigOperators

namespace Main7

variable {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq Q]

/-- 不足一单位的总分数亏损可由整数 Hall 吸收，得到互异的实际供给点。 -/
theorem exists_distinct_payment_of_credit (N : A → Finset Q) (flow : A → Q → ℚ)
    (loss : A → ℚ) (loss_nonneg : ∀ a, 0 ≤ loss a)
    (flow_nonneg : ∀ a q, 0 ≤ flow a q)
    (flow_only_neighbours : ∀ a q, q ∉ N a → flow a q = 0)
    (row : ∀ a, 1 - loss a ≤ ∑ q : Q, flow a q)
    (column : ∀ q, (∑ a : A, flow a q) ≤ 1)
    (total_loss : (∑ a : A, loss a) < 1) :
    ∃ f : A → Q, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro X
  let Y := X.biUnion N
  have row_sum (a : A) (ha : a ∈ X) :
      (∑ q : Q, flow a q) = ∑ q ∈ Y, flow a q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    apply flow_only_neighbours
    intro hqa
    exact hq (Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩)
  have hbound : (X.card : ℚ) - (∑ a ∈ X, loss a) ≤ (Y.card : ℚ) := calc
    _ = ∑ a ∈ X, (1 - loss a) := by simp [Finset.sum_sub_distrib]
    _ ≤ ∑ a ∈ X, ∑ q ∈ Y, flow a q := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← row_sum a ha]
      exact row a
    _ = ∑ q ∈ Y, ∑ a ∈ X, flow a q := Finset.sum_comm
    _ ≤ ∑ _q ∈ Y, (1 : ℚ) := by
      apply Finset.sum_le_sum
      intro q _
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
        (fun a _ _ ↦ flow_nonneg a q)).trans (column q)
    _ = (Y.card : ℚ) := by simp
  have hsmall : (∑ a ∈ X, loss a) < 1 := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X)
      (fun a _ _ ↦ loss_nonneg a)).trans_lt total_loss
  change X.card ≤ Y.card
  by_contra! h
  have hnat : Y.card + 1 ≤ X.card := by omega
  have hrat : (Y.card : ℚ) + 1 ≤ (X.card : ℚ) := by exact_mod_cast hnat
  linarith

end Main7

