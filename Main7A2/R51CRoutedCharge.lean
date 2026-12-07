import Main7A2.R51CMarkedQuarticBudget
import Main7A2.SixPaymentGate
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.RoutedCharge
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Rational form of Main7.FlowCut. Sign: positive f is
outgoing surplus (negative f is outgoing debt). -/
def remainder (k : ℤ) (f : V → V → ℚ) (v : V) : ℚ :=
  (H.degree v : ℚ) - (k:ℚ) - ∑ w : V, f v w

private theorem internal_zero (f : V → V → ℚ)
    (anti : ∀ v w, f v w = -f w v) (U : Finset V) :
    (∑ v ∈ U, ∑ w ∈ U, f v w) = 0 := by
  have h : (∑ v ∈ U, ∑ w ∈ U, f v w) = -(∑ v ∈ U, ∑ w ∈ U, f v w) := by
    calc
      (∑ v ∈ U, ∑ w ∈ U, f v w) = ∑ w ∈ U, ∑ v ∈ U, f v w := sum_comm
      _ = ∑ w ∈ U, ∑ v ∈ U, -f w v := by
        apply sum_congr rfl
        intro w _
        apply sum_congr rfl
        intro v _
        exact anti v w
      _ = -(∑ v ∈ U, ∑ w ∈ U, f v w) := by simp only [sum_neg_distrib]
  linarith

theorem r51c_rat_cut_identity (k : ℤ) (f : V → V → ℚ)
    (anti : ∀ v w, f v w = -f w v) (U : Finset V) :
    (cutPayment H k U:ℚ) = (∑ v ∈ U, remainder H k f v) +
      ∑ v ∈ U, ∑ w ∈ univ \ U, ((if H.Adj v w then (1:ℚ) else 0) + f v w) := by
  have hsplit (v : V) : (∑ w : V, f v w) =
      (∑ w ∈ U, f v w) + (∑ w ∈ univ \ U, f v w) := by
    rw [add_comm]
    exact (sum_sdiff (f := f v) (subset_univ U)).symm
  have hflow : (∑ v ∈ U, ∑ w : V, f v w) = ∑ v ∈ U, ∑ w ∈ univ \ U, f v w := by
    simp only [hsplit,sum_add_distrib,internal_zero f anti U,zero_add]
  have hcast (v w : V) : (Int.cast (if H.Adj v w then (1:ℤ) else 0) : ℚ) =
      (if H.Adj v w then (1:ℚ) else 0) := by split_ifs <;> norm_num
  simp only [cutPayment,edgesBetween,neighboursIn,remainder,Int.cast_add,Int.cast_sub,
    Int.cast_sum,Int.cast_natCast,hcast,sum_add_distrib,sum_sub_distrib,hflow]
  ring

/-- C1 R28 protected-set cut gate. No obligation at a protected
vertex, since the deleted shore must avoid it. -/
theorem r51c_protected_cut_nonneg (k : ℤ) (f : V → V → ℚ)
    (anti : ∀ v w, f v w = -f w v)
    (cap : ∀ v w, -f v w ≤ (if H.Adj v w then (1:ℚ) else 0))
    {P U : Finset V} (hPU : Disjoint P U)
    (paid : ∀ v ∉ P, 0 ≤ remainder H k f v) :
    0 ≤ cutPayment H k U := by
  have h : (0:ℚ) ≤ (cutPayment H k U:ℚ) := by
    rw [r51c_rat_cut_identity H k f anti]
    apply add_nonneg
    · exact sum_nonneg (fun v hv => paid v (fun hp => disjoint_left.mp hPU hp hv))
    · apply sum_nonneg
      intro v _
      apply sum_nonneg
      intro w _
      linarith [cap v w]
  exact_mod_cast h

theorem r51c_protected_induced_excess_le (k : ℤ) (f : V → V → ℚ)
    (anti : ∀ v w, f v w = -f w v)
    (cap : ∀ v w, -f v w ≤ (if H.Adj v w then (1:ℚ) else 0))
    {P U : Finset V} (hPU : Disjoint P U)
    (paid : ∀ v ∉ P, 0 ≤ remainder H k f v) :
    inducedExcess H k (univ \ U) ≤ inducedExcess H k univ := by
  rw [inducedExcess_sdiff]
  have h := r51c_protected_cut_nonneg H k f anti cap hPU paid
  omega

end Main7A2.RoutedCharge
#print axioms Main7A2.RoutedCharge.r51c_rat_cut_identity
#print axioms Main7A2.RoutedCharge.r51c_protected_cut_nonneg
#print axioms Main7A2.RoutedCharge.r51c_protected_induced_excess_le
