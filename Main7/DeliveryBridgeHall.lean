import Main7.WeightedHall

open Finset
open scoped BigOperators

namespace Main7

variable {A Q : Type*} [Fintype A] [Fintype Q] [DecidableEq Q]

/-- 整数容量版 Hall。只需在一整份容量恰好耗尽时另证邻域足够。 -/
theorem exists_distinct_payment_of_scaled_capacity
    (N : A → Finset Q) (cap : ℕ) (flow : A → Q → ℕ)
    (loss : A → ℕ) (honly : ∀ a q, q ∉ N a → flow a q = 0)
    (hrow : ∀ a, cap ≤ (∑ q : Q, flow a q) + loss a)
    (hcol : ∀ q, (∑ a : A, flow a q) ≤ cap)
    (htotal : (∑ a : A, loss a) ≤ cap)
    (htight : ∀ X : Finset A, (∑ a ∈ X, loss a) = cap →
      X.card ≤ (X.biUnion N).card) :
    ∃ f : A → Q, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  apply (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp
  intro X
  let Y := X.biUnion N
  have hrestriction (a : A) (ha : a ∈ X) : (∑ q : Q, flow a q) = ∑ q ∈ Y, flow a q := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    exact honly a q (fun hqa ↦ hq (Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩))
  have hsum : X.card * cap ≤ Y.card * cap + ∑ a ∈ X, loss a := by
    calc
      _ = ∑ _a ∈ X, cap := by simp
      _ ≤ ∑ a ∈ X, ((∑ q ∈ Y, flow a q) + loss a) := by
        apply Finset.sum_le_sum
        intro a ha
        rw [← hrestriction a ha]
        exact hrow a
      _ = (∑ q ∈ Y, ∑ a ∈ X, flow a q) + ∑ a ∈ X, loss a := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := X)]
      _ ≤ (∑ _q ∈ Y, cap) + ∑ a ∈ X, loss a := by
        gcongr
        exact (Finset.sum_le_sum_of_subset (Finset.subset_univ X)).trans (hcol _)
      _ = _ := by simp
  have hX : (∑ a ∈ X, loss a) ≤ cap :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ X)).trans htotal
  by_cases hsat : (∑ a ∈ X, loss a) = cap
  · exact htight X hsat
  · by_contra! hbad
    change Y.card < X.card at hbad
    have hcontr := Nat.mul_le_mul_right cap (Nat.succ_le_of_lt hbad)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hcontr
    omega

/-- 无亏损点以外所有主人都有正原荷。总原荷至多二时，六例各亏两份便只可能是全集。 -/
theorem exists_distinct_payment_of_two_unit_charge
    (N : A → Finset Q) (flow : A → Q → ℕ) (bad : A → Prop) [DecidablePred bad]
    (charge : A → ℚ) (hpositive : ∀ a, 0 < charge a)
    (hcharge : ∀ a, bad a → 1 / 3 ≤ charge a)
    (htotal : (∑ a : A, charge a) ≤ 2)
    (honly : ∀ a q, q ∉ N a → flow a q = 0)
    (hrow : ∀ a, 12 ≤ (∑ q : Q, flow a q) + (if bad a then 2 else 0))
    (hcol : ∀ q, (∑ a : A, flow a q) ≤ 12)
    (hsaturation : (∀ a, bad a) → Fintype.card A = 6 →
      Fintype.card A ≤ Fintype.card Q ∧ ∀ q, ∃ a, q ∈ N a) :
    ∃ f : A → Q, Function.Injective f ∧ ∀ a, f a ∈ N a := by
  classical
  let loss (a : A) : ℕ := if bad a then 2 else 0
  have hfactor (a : A) : (loss a : ℚ) ≤ 6 * charge a := by
    by_cases ha : bad a
    · simp [loss, ha]
      linarith [hcharge a ha]
    · simp [loss, ha]
      linarith [hpositive a]
  have hbound (X : Finset A) : (∑ a ∈ X, loss a : ℕ) ≤ 12 := by
    have hr : (∑ a ∈ X, (loss a : ℚ)) ≤ 12 := calc
      _ ≤ ∑ a ∈ X, 6 * charge a := Finset.sum_le_sum (fun a _ ↦ hfactor a)
      _ = 6 * ∑ a ∈ X, charge a := by rw [Finset.mul_sum]
      _ ≤ 6 * ∑ a : A, charge a := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ X) (fun a _ _ ↦
          (hpositive a).le)) (by norm_num)
      _ ≤ _ := by linarith
    exact_mod_cast hr
  refine exists_distinct_payment_of_scaled_capacity N 12 flow loss honly hrow hcol
    (hbound univ) ?_
  intro X hsat
  let B := X.filter bad
  have hB : B.card = 6 := by
    have hl : (∑ a ∈ X, loss a) = B.card * 2 := by
      unfold loss B
      rw [← Finset.sum_filter]
      simp
    omega
  have hBcharge : (2 : ℚ) ≤ ∑ a ∈ B, charge a := calc
    _ = ∑ _a ∈ B, (1 / 3 : ℚ) := by simp [hB]; norm_num
    _ ≤ _ := Finset.sum_le_sum (fun a ha ↦ hcharge a (mem_filter.mp ha).2)
  have hBall (a : A) : a ∈ B := by
    by_contra ha
    have hi : insert a B ⊆ (univ : Finset A) := Finset.subset_univ _
    have hu := Finset.sum_le_sum_of_subset_of_nonneg hi (fun b _ _ ↦ (hpositive b).le)
    rw [Finset.sum_insert ha] at hu
    linarith [hpositive a]
  have hBuniv : B = univ := Finset.eq_univ_of_forall hBall
  have hXu : X = univ := Finset.eq_univ_of_forall (fun a ↦ (mem_filter.mp (hBall a)).1)
  have ha : Fintype.card A = 6 := by simpa [hBuniv] using hB
  obtain ⟨hcard, hcover⟩ := hsaturation (fun a ↦ (mem_filter.mp (hBall a)).2) ha
  have hYu : X.biUnion N = univ := by
    apply Finset.eq_univ_of_forall
    intro q
    obtain ⟨a, hqa⟩ := hcover q
    exact Finset.mem_biUnion.mpr ⟨a, (mem_filter.mp (hBall a)).1, hqa⟩
  rw [hYu, hXu, Finset.card_univ, Finset.card_univ]
  exact hcard

end Main7

