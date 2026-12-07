import Main7A2.CollabR1EqualityCore

open Finset
open scoped BigOperators

namespace Main7A2.Collab.R1Equality

variable {W : Type*} [DecidableEq W]

/-- The full R1 accounting identity in the four-low equality case.
All low receivers attain their exact lower receipts, and no full
vertex is clean. The budget is in sixths of one charge unit. -/
theorem four_low_budget_eq (C A Q : Finset W) (receipt : W → ℕ) (clean : ℕ)
    (hlow : C.card + A.card = 4)
    (hfull : Q.card ≤ 2*C.card+A.card+2)
    (hc : ∀ a ∈ C, 15 ≤ receipt a)
    (ha : ∀ a ∈ A, 9 ≤ receipt a)
    (hbudget : (∑ a ∈ C, receipt a)+(∑ a ∈ A,receipt a) ≤ 6*(Q.card-clean)) :
    Q.card = 2*C.card+A.card+2 ∧ clean=0 ∧
      (∀ a ∈ C, receipt a=15) ∧ (∀ a ∈ A, receipt a=9) := by
  have hcS := sum_le_sum (s:=C) hc
  have haS := sum_le_sum (s:=A) ha
  have hcN : C.card*15 ≤ ∑ a∈C,receipt a := by simpa using hcS
  have haN : A.card*9 ≤ ∑ a∈A,receipt a := by simpa using haS
  have hq : Q.card=2*C.card+A.card+2 := by omega
  have hz : clean=0 := by omega
  have hcE : (∑ a∈C,receipt a)=C.card*15 := by omega
  have haE : (∑ a∈A,receipt a)=A.card*9 := by omega
  refine ⟨hq,hz,?_,?_⟩
  · have h : (∑ _a∈C,(15:ℕ))=∑ a∈C,receipt a := by simp [hcE]
    intro a ha
    exact ((sum_eq_sum_iff_of_le hc).mp h a ha).symm
  · have h : (∑ _a∈A,(9:ℕ))=∑ a∈A,receipt a := by simp [haE]
    intro a hb
    exact ((sum_eq_sum_iff_of_le ha).mp h a hb).symm

/-- In a loose cubic row, exact receipt fifteen implies precisely two
private full supports and one shared full support. -/
theorem cubic_receipt_eq_shape (F : Finset W) (owners : W → ℕ)
    (hsize : F.card = 3)
    (hpos : ∀ q ∈ F, 1 ≤ owners q)
    (hcap : ∀ q ∈ F, owners q ≤ 2)
    (hreceipt : (∑ q∈F, 6 / owners q)=15) :
    (F.filter (fun q => owners q=1)).card=2 ∧
      (F.filter (fun q => owners q=2)).card=1 := by
  classical
  let P := F.filter (fun q => owners q=1)
  let S := F.filter (fun q => owners q=2)
  have hdis : Disjoint P S := by
    apply disjoint_left.mpr
    intro q hp hs
    have hp' := (mem_filter.mp hp).2
    have hs' := (mem_filter.mp hs).2
    omega
  have hcover : P∪S=F := by
    ext q
    constructor
    · intro hq
      rcases mem_union.mp hq with h|h
      · exact (mem_filter.mp h).1
      · exact (mem_filter.mp h).1
    · intro hq
      have h : owners q=1 ∨ owners q=2 := by
        have := hpos q hq
        have := hcap q hq
        omega
      rcases h with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq,h⟩)
  have hcard := card_union_of_disjoint hdis
  rw [hcover,hsize] at hcard
  have hP : (∑ q∈P,6 / owners q)=∑ _q∈P,(6:ℕ) := by
    apply sum_congr rfl
    intro q hq
    simp [(mem_filter.mp hq).2]
  have hS : (∑ q∈S,6 / owners q)=∑ _q∈S,(3:ℕ) := by
    apply sum_congr rfl
    intro q hq
    simp [(mem_filter.mp hq).2]
  rw [← hcover,sum_union hdis,hP,hS] at hreceipt
  simp at hreceipt
  change P.card=2 ∧ S.card=1
  omega

/-- With one quartic in the equality profile, all its three shared
full supports must have a cubic owner. The published Lemma 2.6
terminal therefore reduces the profile to a contradiction. This lemma
records just the abstract set implication; it does not assume that
the published adjacency theorem has already been formalized. -/
theorem single_quartic_shared_all_cubic
    (F : Finset W) (C : Finset W)
    (hshare : ∀ q∈F, q∈C)
    (hfree : ∃ q∈F, q∉C) : False := by
  obtain ⟨q,hq,hn⟩ := hfree
  exact hn (hshare q hq)

end Main7A2.Collab.R1Equality

#print axioms Main7A2.Collab.R1Equality.four_low_budget_eq
#print axioms Main7A2.Collab.R1Equality.cubic_receipt_eq_shape
