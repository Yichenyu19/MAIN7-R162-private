import Main7.FlowCut
import Main7.Kernel

open Finset
open Classical
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F H : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
private theorem neighbourIndicator_le (hFH : F ≤ H) (v w : V) :
    (if F.Adj v w then 1 else 0 : ℤ) ≤ (if H.Adj v w then 1 else 0 : ℤ) := by
  by_cases h : F.Adj v w
  · simp [h, hFH h]
  · by_cases he : H.Adj v w <;> simp [h, he]

/-- 在同一实际岸上增添原边只会增加所计度超额。 -/
theorem inducedExcess_mono_graph (hFH : F ≤ H) (base : ℤ) (U : Finset V) :
    inducedExcess F base U ≤ inducedExcess H base U := by
  apply Finset.sum_le_sum
  intro v _
  apply sub_le_sub_right
  exact Finset.sum_le_sum (fun w _ ↦ neighbourIndicator_le hFH v w)

/-- 如果真有一条额外的边，整图度超额严格增大。 -/
theorem inducedExcess_univ_strict_mono_graph (hFH : F < H) (base : ℤ) :
    inducedExcess F base univ < inducedExcess H base univ := by
  have hback : ¬ H ≤ F := not_le_of_gt hFH
  obtain ⟨v, w, he, hn⟩ : ∃ v w, H.Adj v w ∧ ¬ F.Adj v w := by
    change ¬ (∀ ⦃v w : V⦄, H.Adj v w → F.Adj v w) at hback
    push Not at hback
    exact hback
  apply Finset.sum_lt_sum
  · intro a _
    apply sub_le_sub_right
    exact Finset.sum_le_sum (fun b _ ↦ neighbourIndicator_le hFH.le a b)
  · refine ⟨v, mem_univ _, ?_⟩
    apply sub_lt_sub_right
    apply Finset.sum_lt_sum
    · exact fun b _ ↦ neighbourIndicator_le hFH.le v b
    · exact ⟨w, mem_univ _, by simp [he, hn]⟩

private theorem double_complement (U : Finset V) : univ \ (univ \ U) = U := by
  ext v
  by_cases hv : v ∈ U <;> simp [hv]

/-- 若所有真核的支撑度超额下界超过宿主总超额，则一份物理流即可排尽真核。
密度前件由具体降阶层提供，例如六临界密度定理。 -/
theorem hasKColouring_of_flow_lt_kernel_bound (colours : ℕ) (base threshold : ℤ)
    (f : V → V → ℤ) (anti : ∀ v w, f v w = -f w v)
    (capacity : ∀ v w, -f v w ≤ (if H.Adj v w then 1 else 0 : ℤ))
    (paid : ∀ v, 0 ≤ remainingCharge H base f v)
    (global : inducedExcess H base univ < threshold)
    (bound : ∀ F : SimpleGraph V, F ≤ H → EdgeMinimalObstruction F colours →
      threshold ≤ inducedExcess F base (univ.filter fun v ↦ v ∈ F.support)) :
    HasKColouring H colours := by
  by_contra huncolourable
  obtain ⟨F, hFH, hF⟩ := exists_edgeMinimalObstruction huncolourable
  let U : Finset V := univ.filter fun v ↦ v ∈ F.support
  have hc := inducedExcess_sdiff_le_of_flow H base f anti capacity paid (univ \ U)
  rw [double_complement U] at hc
  exact (not_lt_of_ge ((bound F hFH hF).trans
    ((inducedExcess_mono_graph hFH base U).trans hc))) global

/-- 严格割使支撑只能是全图。若核达到整图密度，极小核保留宿主的全部原边。 -/
theorem whole_obstruction_of_strict_cut_at_bound (colours : ℕ) (base threshold : ℤ)
    (global : inducedExcess H base univ ≤ threshold)
    (strict : ∀ U : Finset V, U.Nonempty → 0 < cutPayment H base U)
    (bound : ∀ F : SimpleGraph V, F ≤ H → EdgeMinimalObstruction F colours →
      threshold ≤ inducedExcess F base (univ.filter fun v ↦ v ∈ F.support))
    (huncolourable : ¬ HasKColouring H colours) :
    EdgeMinimalObstruction H colours := by
  obtain ⟨F, hFH, hF⟩ := exists_edgeMinimalObstruction huncolourable
  let U : Finset V := univ.filter fun v ↦ v ∈ F.support
  have hlower : threshold ≤ inducedExcess H base U :=
    (bound F hFH hF).trans (inducedExcess_mono_graph hFH base U)
  have hU : U = univ := by
    by_contra heq
    have hcomp : (univ \ U).Nonempty := by
      rw [Finset.eq_univ_iff_forall] at heq
      push Not at heq
      exact ⟨heq.choose, Finset.mem_sdiff.mpr ⟨mem_univ _, heq.choose_spec⟩⟩
    have hpos := strict _ hcomp
    have hid := inducedExcess_sdiff H base (univ \ U)
    rw [double_complement U] at hid
    omega
  have heq : F = H := by
    by_contra hn
    have hless := inducedExcess_univ_strict_mono_graph (lt_of_le_of_ne hFH hn) base
    have hFbound : threshold ≤ inducedExcess F base U := bound F hFH hF
    rw [hU] at hFbound
    omega
  exact heq ▸ hF

end Main7

