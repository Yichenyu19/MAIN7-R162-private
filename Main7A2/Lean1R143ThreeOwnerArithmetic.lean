import Mathlib.Tactic

namespace Main7A2.Lean1R143.ThreeOwnerArithmetic

/-- Numerical profile after the ordinary quartic/triple reduction.
q counts the triple supports incident with each of the three owners.
The two last constraints are the historical double-six and triple-six rules.
No claim of graph realization is made by this structure. -/
structure Row (q : ℕ) where
  six : ℕ
  priv : ℕ
  dbl : ℕ
  slots : six + priv + dbl + q = 5
  six_le : six ≤ 3
  triple_six : six = 3 → priv = 2
  double_six : six = 2 → 2 ≤ priv + dbl

/-- Six times the true ordinary charge, from the slot formula. -/
def Row.score {q : ℕ} (R : Row q) : ℤ :=
  9 - 3*(R.six : ℤ) + 3*(R.priv : ℤ) - (q:ℤ)

theorem q0_score_min (R : Row 0) : 3 ≤ R.score := by
  have h := R.six_le
  have ht := R.triple_six
  unfold Row.score
  omega

theorem q1_score_min (R : Row 1) : 2 ≤ R.score := by
  have h := R.six_le
  have ht := R.triple_six
  have hs := R.slots
  unfold Row.score
  omega

theorem q0_half_type (R : Row 0) (h : R.score = 3) :
    R.six = 2 ∧ R.priv = 0 ∧ R.dbl = 3 := by
  have ht := R.triple_six
  have hs := R.slots
  have hm := R.six_le
  unfold Row.score at h
  omega

theorem q0_one_type (R : Row 0) (h : R.score = 6) :
    (R.six = 1 ∧ R.priv = 0 ∧ R.dbl = 4) ∨
    (R.six = 2 ∧ R.priv = 1 ∧ R.dbl = 2) ∨
    (R.six = 3 ∧ R.priv = 2 ∧ R.dbl = 0) := by
  have ht := R.triple_six
  have hs := R.slots
  have hm := R.six_le
  unfold Row.score at h
  omega

theorem q1_third_type (R : Row 1) (h : R.score = 2) :
    R.six = 2 ∧ R.priv = 0 ∧ R.dbl = 2 := by
  have ht := R.triple_six
  have hs := R.slots
  have hm := R.six_le
  unfold Row.score at h
  omega

theorem q1_five_sixths_type (R : Row 1) (h : R.score = 5) :
    (R.six = 1 ∧ R.priv = 0 ∧ R.dbl = 3) ∨
    (R.six = 2 ∧ R.priv = 1 ∧ R.dbl = 1) := by
  have ht := R.triple_six
  have hs := R.slots
  have hm := R.six_le
  unfold Row.score at h
  omega

theorem q1_four_thirds_type (R : Row 1) (h : R.score = 8) :
    (R.six = 0 ∧ R.priv = 0 ∧ R.dbl = 4) ∨
    (R.six = 1 ∧ R.priv = 1 ∧ R.dbl = 2) ∨
    (R.six = 2 ∧ R.priv = 2 ∧ R.dbl = 0) := by
  have ht := R.triple_six
  have hs := R.slots
  have hm := R.six_le
  unfold Row.score at h
  omega

theorem q0_total_nine (A B C : Row 0)
    (h : A.score + B.score + C.score = 9) :
    A.score = 3 ∧ B.score = 3 ∧ C.score = 3 := by
  have ha := q0_score_min A
  have hb := q0_score_min B
  have hc := q0_score_min C
  omega

theorem q0_total_twelve (A B C : Row 0)
    (h : A.score + B.score + C.score = 12) :
    (A.score = 6 ∧ B.score = 3 ∧ C.score = 3) ∨
    (A.score = 3 ∧ B.score = 6 ∧ C.score = 3) ∨
    (A.score = 3 ∧ B.score = 3 ∧ C.score = 6) := by
  have ha := q0_score_min A
  have hb := q0_score_min B
  have hc := q0_score_min C
  unfold Row.score at *
  omega

theorem q1_total_six (A B C : Row 1)
    (h : A.score + B.score + C.score = 6) :
    A.score = 2 ∧ B.score = 2 ∧ C.score = 2 := by
  have ha := q1_score_min A
  have hb := q1_score_min B
  have hc := q1_score_min C
  omega

theorem q1_total_nine (A B C : Row 1)
    (h : A.score + B.score + C.score = 9) :
    (A.score = 5 ∧ B.score = 2 ∧ C.score = 2) ∨
    (A.score = 2 ∧ B.score = 5 ∧ C.score = 2) ∨
    (A.score = 2 ∧ B.score = 2 ∧ C.score = 5) := by
  have ha := q1_score_min A
  have hb := q1_score_min B
  have hc := q1_score_min C
  unfold Row.score at *
  omega

theorem q1_total_twelve (A B C : Row 1)
    (h : A.score + B.score + C.score = 12) :
    (A.score = 8 ∧ B.score = 2 ∧ C.score = 2) ∨
    (A.score = 2 ∧ B.score = 8 ∧ C.score = 2) ∨
    (A.score = 2 ∧ B.score = 2 ∧ C.score = 8) ∨
    (A.score = 2 ∧ B.score = 5 ∧ C.score = 5) ∨
    (A.score = 5 ∧ B.score = 2 ∧ C.score = 5) ∨
    (A.score = 5 ∧ B.score = 5 ∧ C.score = 2) := by
  have ha := q1_score_min A
  have hb := q1_score_min B
  have hc := q1_score_min C
  unfold Row.score at *
  omega

end Main7A2.Lean1R143.ThreeOwnerArithmetic

#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_half_type
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_one_type
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_third_type
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_five_sixths_type
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_four_thirds_type
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_total_nine
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_total_twelve
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_total_six
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_total_nine
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_total_twelve
