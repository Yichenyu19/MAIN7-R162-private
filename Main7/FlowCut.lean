import Main7.IntegerCut

open Finset
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- 整数流 f 的正方向为离开顶点。 -/
def remainingCharge (k : ℤ) (f : V → V → ℤ) (v : V) : ℤ :=
  (H.degree v : ℤ) - k - ∑ w : V, f v w

omit [Fintype V] [DecidableEq V] in
private theorem sum_internalFlow_zero (f : V → V → ℤ)
    (anti : ∀ v w, f v w = -f w v) (U : Finset V) :
    (∑ v ∈ U, ∑ w ∈ U, f v w) = 0 := by
  have h : (∑ v ∈ U, ∑ w ∈ U, f v w) = -(∑ v ∈ U, ∑ w ∈ U, f v w) := by
    calc
      (∑ v ∈ U, ∑ w ∈ U, f v w) = ∑ w ∈ U, ∑ v ∈ U, f v w := Finset.sum_comm
      _ = ∑ w ∈ U, ∑ v ∈ U, -f w v := by
        apply Finset.sum_congr rfl
        intro w _
        apply Finset.sum_congr rfl
        intro v _
        exact anti v w
      _ = -(∑ v ∈ U, ∑ w ∈ U, f v w) := by simp only [Finset.sum_neg_distrib]
  omega

/-- 真割付款恰是岸内的余荷与物理边上的剩余跨割容量。 -/
theorem cutPayment_eq_charge_and_flow_capacity (k : ℤ) (f : V → V → ℤ)
    (anti : ∀ v w, f v w = -f w v) (U : Finset V) :
    cutPayment H k U = (∑ v ∈ U, remainingCharge H k f v) +
      ∑ v ∈ U, ∑ w ∈ univ \ U, ((if H.Adj v w then 1 else 0) + f v w) := by
  have hsplit (v : V) : (∑ w : V, f v w) =
      (∑ w ∈ U, f v w) + (∑ w ∈ univ \ U, f v w) := by
    rw [add_comm]
    exact (Finset.sum_sdiff (f := f v) (Finset.subset_univ U)).symm
  have hflow : (∑ v ∈ U, ∑ w : V, f v w) = ∑ v ∈ U, ∑ w ∈ univ \ U, f v w := by
    simp only [hsplit, Finset.sum_add_distrib, sum_internalFlow_zero f anti U, zero_add]
  simp only [cutPayment, remainingCharge, edgesBetween, neighboursIn,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, hflow]
  ring

/-- 每条真边最多输送一单位，有效整数流一次性证出所有割非负。 -/
theorem cutPayment_nonneg_of_flow (k : ℤ) (f : V → V → ℤ)
    (anti : ∀ v w, f v w = -f w v)
    (capacity : ∀ v w, -f v w ≤ (if H.Adj v w then 1 else 0 : ℤ))
    (paid : ∀ v, 0 ≤ remainingCharge H k f v) (U : Finset V) :
    0 ≤ cutPayment H k U := by
  rw [cutPayment_eq_charge_and_flow_capacity H k f anti]
  apply add_nonneg
  · exact Finset.sum_nonneg (fun v _ ↦ paid v)
  · apply Finset.sum_nonneg
    intro v _
    apply Finset.sum_nonneg
    intro w _
    have h := capacity v w
    omega

/-- 整数流同时控制每个实际诱导子图的度超额。 -/
theorem inducedExcess_sdiff_le_of_flow (k : ℤ) (f : V → V → ℤ)
    (anti : ∀ v w, f v w = -f w v)
    (capacity : ∀ v w, -f v w ≤ (if H.Adj v w then 1 else 0 : ℤ))
    (paid : ∀ v, 0 ≤ remainingCharge H k f v) (U : Finset V) :
    inducedExcess H k (univ \ U) ≤ inducedExcess H k univ := by
  rw [inducedExcess_sdiff]
  have h := cutPayment_nonneg_of_flow H k f anti capacity paid U
  omega

end Main7

