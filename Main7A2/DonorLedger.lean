import Main7.IntegerCut

open Finset
open scoped BigOperators

namespace Main7A2

/-- A2 two_vertices.tex, donor incidence: an injective selection with only
one remaining colour per terminal and the cross-occurrence rule has at most
three terminals. The proof partitions all other terminals by their orientation
towards one chosen terminal, avoiding enumeration or a quadratic estimate. -/
theorem cross_selection_card_le_three {I C : Type*} [DecidableEq I]
    [DecidableEq C] (S : Finset I) (p q : I → C)
    (hinj : Set.InjOn p (↑S : Set I))
    (hcross : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → q i = p j ∨ q j = p i) :
    S.card ≤ 3 := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi⟩ := hn
    let A := (S.erase i).filter (fun j => q i = p j)
    let B := (S.erase i).filter (fun j => q j = p i)
    have hA : A.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj l hl
      have hj' := Finset.mem_filter.mp hj
      have hl' := Finset.mem_filter.mp hl
      exact hinj (Finset.mem_erase.mp hj'.1).2
        (Finset.mem_erase.mp hl'.1).2 (hj'.2.symm.trans hl'.2)
    have hB : B.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro j hj l hl
      have hj' := Finset.mem_filter.mp hj
      have hl' := Finset.mem_filter.mp hl
      obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj'.1
      obtain ⟨hli, hlS⟩ := Finset.mem_erase.mp hl'.1
      by_contra hne
      rcases hcross j hjS l hlS hne with hh | hh
      · exact hli ((hinj hi hlS (hj'.2.symm.trans hh)).symm)
      · exact hji ((hinj hi hjS (hl'.2.symm.trans hh)).symm)
    have hsub : S.erase i ⊆ A ∪ B := by
      intro j hj
      obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
      rcases hcross i hi j hjS hji.symm with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, h⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    rw [Finset.card_erase_of_mem hi] at hcard
    omega
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [he]

/-- Exact incidence count on actual vertices. The hypotheses of six donor
neighbours per parent and a disjoint parent-pair count are separate proof
obligations; no abstract multiplicities are substituted for physical edges. -/
theorem donor_incidence_ledger {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P D : Finset V) (t : ℕ)
    (hP : P.card = 2*t)
    (hparent : ∀ v ∈ P, Main7.neighboursIn G D v = 6)
    (hcap : ∀ v ∈ D, Main7.neighboursIn G P v ≤ 5) :
    12 * (t : ℤ) ≤ 5 * (D.card : ℤ) ∧
    12 * (t : ℤ) ≤ 4 * (D.card : ℤ) +
      ((D.filter (fun v => Main7.neighboursIn G P v = 5)).card : ℤ) := by
  classical
  have hsum : Main7.edgesBetween G P D = 12 * (t : ℤ) := by
    unfold Main7.edgesBetween
    calc
      _ = ∑ v ∈ P, (6 : ℤ) := Finset.sum_congr rfl hparent
      _ = 12 * (t : ℤ) := by simp [hP]; ring
  rw [Main7.edgesBetween_comm] at hsum
  unfold Main7.edgesBetween at hsum
  have h5 : (∑ v ∈ D, Main7.neighboursIn G P v) ≤ ∑ v ∈ D, (5 : ℤ) :=
    Finset.sum_le_sum hcap
  have h4 : (∑ v ∈ D, Main7.neighboursIn G P v) ≤
      ∑ v ∈ D, (4 + if Main7.neighboursIn G P v = 5 then (1 : ℤ) else 0) := by
    apply Finset.sum_le_sum
    intro v hv
    have h := hcap v hv
    split_ifs with he <;> omega
  have hq : (∑ v ∈ D, if Main7.neighboursIn G P v = 5 then (1 : ℤ) else 0) =
      ((D.filter (fun v => Main7.neighboursIn G P v = 5)).card : ℤ) := by
    rw [← Finset.sum_filter]
    simp
  rw [Finset.sum_add_distrib, hq] at h4
  simp only [Finset.sum_const, nsmul_eq_mul] at h5 h4
  constructor <;> omega

end Main7A2
