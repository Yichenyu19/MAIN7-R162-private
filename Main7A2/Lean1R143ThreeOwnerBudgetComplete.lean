import Main7A2.Lean1R143ThreeOwnerStrongTerminal

namespace Main7A2.Lean1R143.ThreeOwnerArithmetic

variable {q : ℕ} {A B C : Row q}

/-- Cyclic relabelling keeps the same physical counts and all
incidence contracts. The three labels are not a mathematical
restriction on the use of the terminal lemmas. -/
def Incidence.rotate (I : Incidence A B C) : Incidence B C A where
  ab := I.bc
  ac := I.ab
  bc := I.ac
  ma := I.mb
  mb := I.mc
  mc := I.ma
  h := I.h
  g := I.g
  N := I.N
  L := I.L
  rowA := by have h := I.rowB; omega
  rowB := by have h := I.rowC; omega
  rowC := I.rowA
  strongA := I.strongB
  strongB := I.strongC
  strongC := I.strongA
  capAB := I.capBC
  capAC := fun h => I.capAB (h.elim Or.inr Or.inl)
  capBC := fun h => I.capAC (h.elim Or.inr Or.inl)
  doubleAB := I.doubleBC
  doubleAC := fun hB hA => I.doubleAB hA hB
  doubleBC := fun hC hA => I.doubleAC hA hC
  disjointAB := I.disjointBC
  disjointAC := by
    intro h hp
    have hh := I.disjointAB (h.elim Or.inr Or.inl) hp
    omega
  disjointBC := by
    intro h hp
    have hh := I.disjointAC (h.elim Or.inr Or.inl) hp
    omega
  disjointAll := by
    intro hBC hpBC hBA hpBA hCA hpCA
    have hh := I.disjointAll (hBA.elim Or.inr Or.inl) hpBA
      (hCA.elim Or.inr Or.inl) hpCA hBC hpBC
    omega
  marked_slack := by have hh := I.marked_slack; omega
  no_private_cubic := fun hh => I.no_private_cubic (by omega)
  one_private_cubic := fun hn hh => I.one_private_cubic hn (by omega)

theorem rotate_mixed (I : Incidence A B C) : I.rotate.mixed = I.mixed := by
  simp only [Incidence.rotate,Incidence.mixed]
  omega

/-- The actual one-sided double-six cap is stronger than the older
both-double-six cap in the labelled R92 incidence model. -/
structure StrongPairs (I : Incidence A B C) : Prop where
  ab : A.six = 2 ∨ B.six = 2 → I.ab + q ≤ 1
  ac : A.six = 2 ∨ C.six = 2 → I.ac + q ≤ 1
  bc : B.six = 2 ∨ C.six = 2 → I.bc + q ≤ 1

theorem StrongPairs.rotate {I : Incidence A B C} (S : StrongPairs I) :
    StrongPairs I.rotate := by
  constructor
  · exact S.bc
  · intro h
    exact S.ab (h.elim Or.inr Or.inl)
  · intro h
    exact S.ac (h.elim Or.inr Or.inl)

/-- Budget inputs are written with the integral charge score.
2 z + N + 2 sigma = 4, L + b = 4 sigma + 5 z - 3.
The quartic boundary is even and is not two. -/
structure PhysicalBudget {q : ℕ} {A B C : Row q}
    (I : Incidence A B C) where
  clean : ℕ
  excess : A.score+B.score+C.score+6*(clean:ℤ)+3*(I.N:ℤ) = 12
  slack : 3*((I.L:ℤ)+I.mixed)+9 =
    2*(A.score+B.score+C.score)+15*(clean:ℤ)
  parity : Even (I.N+I.mixed)
  not_two : I.N+I.mixed ≠ 2

/-- One triple slot forces a private support at every double-six
owner. Numerically this means every owner's score is at least five. -/
theorem q1_strong_first_score (A B C : Row 1) (I : Incidence A B C)
    (S : StrongPairs I) : 5 ≤ A.score := by
  have hlo := q1_score_min A
  have h := A.six_le
  have hs := A.slots
  have ht := A.triple_six
  by_contra hn
  have h2 : A.score = 2 := by unfold Row.score at *; omega
  obtain ⟨sa,_,_⟩ := q1_third_type A h2
  exact q1_third_owner_impossible_strong A B C I h2
    (S.ab (Or.inl sa)) (S.ac (Or.inl sa))

/-- Complete numerical q=1 exclusion in the stronger model;
no marked-slack or global owner-type split is needed. -/
theorem q1_strong_budget_impossible (A B C : Row 1) (I : Incidence A B C)
    (S : StrongPairs I) (P : PhysicalBudget I) : False := by
  have ha := q1_strong_first_score A B C I S
  have hb := q1_strong_first_score B C A I.rotate S.rotate
  have hc := q1_strong_first_score C A B I.rotate.rotate S.rotate.rotate
  have h := P.excess
  omega

/-- For total charge 2, the two half-charge owners force the
triangle, hence at least two mixed slots. The quartic boundary
then forces four, or contradicts the actual marked slack. -/
theorem q0_two_budget_labelled (A B C : Row 0) (I : Incidence A B C)
    (S : StrongPairs I) (P : PhysicalBudget I)
    (ha : A.score = 3) (hb : B.score = 3) (hc : C.score = 6) : False := by
  have he := P.excess
  have hl := P.slack
  have hn : I.N = 0 := by omega
  have hz : P.clean = 0 := by omega
  obtain ⟨sa,_,_⟩ := q0_half_type A ha
  obtain ⟨sb,_,_⟩ := q0_half_type B hb
  have hac := S.ac (Or.inl sa)
  have hbc := S.bc (Or.inl sb)
  obtain ⟨k,hk⟩ := P.parity
  have hnot := P.not_two
  have hL : I.L+I.mixed = 5 := by omega
  have hm : I.mixed = 0 ∨ I.mixed = 4 := by omega
  exact q0_total_two_impossible_strong A B C I ha hb hc
    (by omega) (by omega) hn hm hL

def PhysicalBudget.rotate {I : Incidence A B C} (P : PhysicalBudget I) :
    PhysicalBudget I.rotate where
  clean := P.clean
  excess := by
    have h := P.excess
    change B.score+C.score+A.score+6*(P.clean:ℤ)+3*(I.N:ℤ)=12
    omega
  slack := by
    have h := P.slack
    rw [rotate_mixed]
    change 3*((I.L:ℤ)+I.mixed)+9 = 2*(B.score+C.score+A.score)+15*(P.clean:ℤ)
    omega
  parity := by simpa only [Incidence.rotate,Incidence.mixed,add_comm,add_left_comm,add_assoc] using P.parity
  not_two := by
    rw [rotate_mixed]
    exact P.not_two

/-- Complete q=0 numerical contradiction, without pre-selecting
which owner has the larger charge. -/
theorem q0_strong_budget_impossible (A B C : Row 0) (I : Incidence A B C)
    (S : StrongPairs I) (P : PhysicalBudget I) : False := by
  have ha := q0_score_min A
  have hb := q0_score_min B
  have hc := q0_score_min C
  have he := P.excess
  have hcases : A.score+B.score+C.score = 9 ∨ A.score+B.score+C.score = 12 := by omega
  rcases hcases with h9 | h12
  · obtain ⟨hA,hB,hC⟩ := q0_total_nine A B C h9
    have hN : I.N = 1 := by omega
    have hz : P.clean = 0 := by omega
    have hL := P.slack
    obtain ⟨k,hk⟩ := P.parity
    have hm : I.mixed = 3 ∨ I.mixed = 1 := by omega
    have hnot := P.not_two
    have hm3 : I.mixed = 3 := by omega
    exact q0_total_three_halves_impossible A B C I hA hB hC hN (by omega) hm3
  · rcases q0_total_twelve A B C h12 with h | h | h
    · exact q0_two_budget_labelled B C A I.rotate S.rotate P.rotate h.2.1 h.2.2 h.1
    · exact q0_two_budget_labelled C A B I.rotate.rotate S.rotate.rotate P.rotate.rotate h.2.2 h.1 h.2.1
    · exact q0_two_budget_labelled A B C I S P h.1 h.2.1 h.2.2

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_strong_budget_impossible
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_strong_budget_impossible
