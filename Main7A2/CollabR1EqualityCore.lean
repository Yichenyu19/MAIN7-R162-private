import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

open Finset
open scoped BigOperators

namespace Main7A2.Collab.R1Equality

variable {W : Type*} [DecidableEq W]

/-- Equality in the quartic R1 receipt is rigid. The local hypotheses
are exactly the two-full privacy and saturated-crowd privacy clauses.
No graph order assumption occurs. -/
theorem quartic_receipt_eq_shape (F : Finset W) (owners : W → ℕ)
    (hsize : 2 ≤ F.card)
    (hpos : ∀ q ∈ F, 1 ≤ owners q)
    (hcap : ∀ q ∈ F, owners q ≤ 3)
    (htwo : F.card = 2 → ∀ q ∈ F, owners q = 1)
    (hcrowd : ∀ q ∈ F, owners q = 3 → ∀ p ∈ F, p ≠ q → owners p = 1)
    (hreceipt : (∑ q ∈ F, 6 / owners q) = 9) :
    F.card = 3 ∧ ∀ q ∈ F, owners q = 2 := by
  classical
  have hF3 : 3 ≤ F.card := by
    by_contra hn
    have hf2 : F.card = 2 := by omega
    have he : (∑ q ∈ F, 6 / owners q) = ∑ _q ∈ F, (6 : ℕ) := by
      apply sum_congr rfl
      intro q hq
      simp [htwo hf2 q hq]
    rw [he] at hreceipt
    simp [hf2] at hreceipt
  have hno3 (q : W) (hq : q ∈ F) : owners q ≠ 3 := by
    intro hq3
    have hrest : (∑ p ∈ F.erase q, 6 / owners p) = ∑ _p ∈ F.erase q, (6 : ℕ) := by
      apply sum_congr rfl
      intro p hp
      simp [hcrowd q hq hq3 p (mem_erase.mp hp).2 (mem_erase.mp hp).1]
    have hs := sum_erase_add F (fun p => 6 / owners p) hq
    rw [hrest, hq3, hreceipt] at hs
    simp [card_erase_of_mem hq] at hs
    omega
  have hpoint (q : W) (hq : q ∈ F) : 3 ≤ 6 / owners q := by
    have h : owners q = 1 ∨ owners q = 2 := by
      have := hpos q hq
      have := hcap q hq
      have := hno3 q hq
      omega
    rcases h with h|h <;> simp [h]
  have hsum := sum_le_sum (s:=F) hpoint
  rw [hreceipt] at hsum
  simp at hsum
  have hf : F.card = 3 := by omega
  refine ⟨hf, ?_⟩
  have he : (∑ _q ∈ F, (3 : ℕ)) = ∑ q ∈ F, 6 / owners q := by
    simp [hf,hreceipt]
  intro q hq
  have hpay := (sum_eq_sum_iff_of_le hpoint).mp he q hq
  have h : owners q = 1 ∨ owners q = 2 := by
    have := hpos q hq
    have := hcap q hq
    have := hno3 q hq
    omega
  rcases h with h|h
  · simp [h] at hpay
  · exact h

/-- With three quartics and one loose cubic, in R1 equality every
quartic has three shared supports. A tight quartic pair cannot exist:
the third quartic would need three shared supports of the sole cubic. -/
theorem three_quartic_no_pair
    (row : Fin 3 → Finset W) (cubic : Finset W)
    (hrow : ∀ i, (row i).card = 3)
    (hshare : ∀ i q, q ∈ row i → q ∈ cubic ∨ ∃ j, j ≠ i ∧ q ∈ row j)
    (hcubic : (cubic.filter (fun q => ∃ i, q ∈ row i)).card ≤ 1)
    {i j : Fin 3} (hij : i ≠ j)
    (hpair : ∀ k, k ≠ i → k ≠ j →
      Disjoint (row k) (row i) ∧ Disjoint (row k) (row j)) : False := by
  classical
  obtain ⟨k,hk,hkn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset (Fin 3)).card < (univ : Finset (Fin 3)).card by simp [hij])
  have hki : k ≠ i := fun h => hkn (by simp [h])
  have hkj : k ≠ j := fun h => hkn (by simp [h])
  obtain ⟨hdi,hdj⟩ := hpair k hki hkj
  have hcover : ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    intro l
    have hset : ({i,j,k}:Finset (Fin 3))=univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      simp [hij,hki.symm,hkj.symm]
    have hm : l ∈ ({i,j,k}:Finset (Fin 3)) := by rw [hset]; exact mem_univ _
    simpa using hm
  have hsub : row k ⊆ cubic.filter (fun q => ∃ i, q ∈ row i) := by
    intro q hq
    refine mem_filter.mpr ⟨?_,⟨k,hq⟩⟩
    rcases hshare k q hq with hc|⟨l,hln,hl⟩
    · exact hc
    · rcases hcover l with e|e|e
      · subst l
        exact False.elim (disjoint_left.mp hdi hq hl)
      · subst l
        exact False.elim (disjoint_left.mp hdj hq hl)
      · exact False.elim (hln e)
  have h := card_le_card hsub
  have := hrow k
  omega

/-- Once the tight quartic pair is excluded, all three quartics have
one quintic neighbour. This cut arithmetic closes n3=1,n4=3 without
any appeal to the small-order classification. -/
theorem three_quartic_five_cut_impossible (n5 e56 e45 e55 : ℕ)
    (hodd : n5 % 2 = 1) (h45 : e45 = 3)
    (hcap : e56 ≤ 6) (hmin : 2*n5+1 ≤ e56)
    (hdegree : 5*n5=e56+e45+2*e55)
    (hnointernal : n5=1 → e55=0) : False := by
  have hn : n5=1 := by omega
  have hz := hnointernal hn
  omega

/-- For a sole quartic and three loose cubics, the order-sixteen
LMZ equality profile has three quintics. Even before using colouring,
the quintic cut demands eight edges but only seven slots remain. -/
theorem one_quartic_three_cubic_order16_impossible
    (n5 e56 e45 e55 : ℕ)
    (h5 : n5=3) (h45 : e45=1) (h55 : e55≤3)
    (hcap : e56≤7) (hdegree : 5*n5=e56+e45+2*e55) : False := by
  omega

end Main7A2.Collab.R1Equality

#print axioms Main7A2.Collab.R1Equality.quartic_receipt_eq_shape
#print axioms Main7A2.Collab.R1Equality.three_quartic_no_pair
#print axioms Main7A2.Collab.R1Equality.three_quartic_five_cut_impossible
#print axioms Main7A2.Collab.R1Equality.one_quartic_three_cubic_order16_impossible
