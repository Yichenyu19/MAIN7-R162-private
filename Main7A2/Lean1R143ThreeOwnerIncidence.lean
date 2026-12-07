import Main7A2.Lean1R143ThreeOwnerArithmetic

namespace Main7A2.Lean1R143.ThreeOwnerArithmetic

/-- Explicit incidence-level contracts from the R92 three-owner argument.
The physical derivation of each field belongs to the graph adapter. -/
structure Incidence {q : ℕ} (A B C : Row q) where
  ab : ℕ
  ac : ℕ
  bc : ℕ
  ma : ℕ
  mb : ℕ
  mc : ℕ
  h : ℕ
  g : ℕ
  N : ℕ
  L : ℕ
  rowA : ab + ac + ma = A.dbl
  rowB : ab + bc + mb = B.dbl
  rowC : ac + bc + mc = C.dbl
  strongA : A.six = 2 → A.priv = 0 → ma ≤ 1
  strongB : B.six = 2 → B.priv = 0 → mb ≤ 1
  strongC : C.six = 2 → C.priv = 0 → mc ≤ 1
  capAB : A.six > 0 ∨ B.six > 0 → ab + q ≤ 2
  capAC : A.six > 0 ∨ C.six > 0 → ac + q ≤ 2
  capBC : B.six > 0 ∨ C.six > 0 → bc + q ≤ 2
  doubleAB : A.six = 2 → B.six = 2 → ab + q ≤ 1
  doubleAC : A.six = 2 → C.six = 2 → ac + q ≤ 1
  doubleBC : B.six = 2 → C.six = 2 → bc + q ≤ 1
  disjointAB : (A.six = 2 ∨ B.six = 2) → 0 < ab + q → A.six + B.six ≤ h
  disjointAC : (A.six = 2 ∨ C.six = 2) → 0 < ac + q → A.six + C.six ≤ h
  disjointBC : (B.six = 2 ∨ C.six = 2) → 0 < bc + q → B.six + C.six ≤ h
  disjointAll :
    (A.six = 2 ∨ B.six = 2) → 0 < ab + q →
    (A.six = 2 ∨ C.six = 2) → 0 < ac + q →
    (B.six = 2 ∨ C.six = 2) → 0 < bc + q →
    A.six + B.six + C.six ≤ h
  marked_slack : 3*h ≤ A.six+B.six+C.six+2*L+ma+mb+mc+2*N+3*g
  no_private_cubic : A.priv+B.priv+C.priv = 0 → g = 0
  one_private_cubic : N = 0 → A.priv+B.priv+C.priv = 1 → g = 0

variable {q : ℕ} {A B C : Row q}

def Incidence.mixed (I : Incidence A B C) : ℕ := I.ma + I.mb + I.mc

/-- q=1, sigma=1: each double-six owner sees two mixed supports,
in violation of the local strong-arm bound. -/
theorem q1_total_one_impossible (A B C : Row 1) (I : Incidence A B C)
    (hA : A.score = 2) (hB : B.score = 2) (hC : C.score = 2) : False := by
  obtain ⟨sa,pa,da⟩ := q1_third_type A hA
  obtain ⟨sb,pb,db⟩ := q1_third_type B hB
  obtain ⟨sc,pc,dc⟩ := q1_third_type C hC
  have hab := I.doubleAB sa sb
  have hac := I.doubleAC sa sc
  have ha := I.strongA sa pa
  have hra := I.rowA
  omega

/-- q=0, sigma=3/2: forced pure triangle and six disjoint marks. -/
theorem q0_total_three_halves_impossible (A B C : Row 0) (I : Incidence A B C)
    (hA : A.score = 3) (hB : B.score = 3) (hC : C.score = 3)
    (hN : I.N = 1) (hL : I.L = 0) (hm : I.mixed = 3) : False := by
  obtain ⟨sa,pa,da⟩ := q0_half_type A hA
  obtain ⟨sb,pb,db⟩ := q0_half_type B hB
  obtain ⟨sc,pc,dc⟩ := q0_half_type C hC
  have hab := I.doubleAB sa sb
  have hac := I.doubleAC sa sc
  have hbc := I.doubleBC sb sc
  have ha := I.strongA sa pa
  have hb := I.strongB sb pb
  have hrc := I.rowC
  have hra := I.rowA
  have hrb := I.rowB
  have hab1 : 0 < I.ab + 0 := by omega
  have hac1 : 0 < I.ac + 0 := by omega
  have hbc1 : 0 < I.bc + 0 := by omega
  have hh := I.disjointAll (Or.inl sa) hab1 (Or.inl sa) hac1 (Or.inl sb) hbc1
  have hg := I.no_private_cubic (by omega)
  have hs := I.marked_slack
  unfold Incidence.mixed at hm
  omega

/-- q=1, sigma=3/2, with the 5/6 owner labelled C. -/
theorem q1_total_three_halves_impossible (A B C : Row 1) (I : Incidence A B C)
    (hA : A.score = 2) (hB : B.score = 2) (hC : C.score = 5)
    (hN : I.N = 1) (hL : I.L = 0) (hm : I.mixed = 3) : False := by
  obtain ⟨sa,pa,da⟩ := q1_third_type A hA
  obtain ⟨sb,pb,db⟩ := q1_third_type B hB
  have hab := I.doubleAB sa sb
  have ha := I.strongA sa pa
  have hra := I.rowA
  rcases q1_five_sixths_type C hC with ⟨sc,pc,dc⟩ | ⟨sc,pc,dc⟩
  · have hh := I.disjointAll (Or.inl sa) (by omega) (Or.inl sa) (by omega) (Or.inl sb) (by omega)
    have hg := I.no_private_cubic (by omega)
    have hs := I.marked_slack
    unfold Incidence.mixed at hm
    omega
  · have hac := I.doubleAC sa sc
    omega

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_total_one_impossible
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_total_three_halves_impossible
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_total_three_halves_impossible
