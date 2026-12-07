import Main7A2.Lean1R143ThreeOwnerIncidence

namespace Main7A2.Lean1R143.ThreeOwnerArithmetic

/-- One third-charge owner already contradicts the strengthened
double-six common-support contract, regardless of the other two
charges. Both incident pure-pair counts must vanish. -/
theorem q1_third_owner_impossible_strong (A B C : Row 1) (I : Incidence A B C)
    (hA : A.score = 2)
    (hAB : I.ab + 1 ≤ 1) (hAC : I.ac + 1 ≤ 1) : False := by
  obtain ⟨sa,pa,da⟩ := q1_third_type A hA
  have ha := I.strongA sa pa
  have hr := I.rowA
  omega

/-- The two half-charge owners require the entire pure triangle.
With the stronger one-sided double-six contract this rules out
even the b=0 entrance in the q=0, sigma=2 profile. -/
theorem q0_total_two_impossible_strong (A B C : Row 0) (I : Incidence A B C)
    (hA : A.score = 3) (hB : B.score = 3) (hC : C.score = 6)
    (hAC : I.ac ≤ 1) (hBC : I.bc ≤ 1)
    (hN : I.N = 0) (hm : I.mixed = 0 ∨ I.mixed = 4)
    (hL : I.L + I.mixed = 5) : False := by
  obtain ⟨sa,pa,da⟩ := q0_half_type A hA
  obtain ⟨sb,pb,db⟩ := q0_half_type B hB
  have hab := I.doubleAB sa sb
  have ha := I.strongA sa pa
  have hb := I.strongB sb pb
  have hra := I.rowA
  have hrb := I.rowB
  have hrc := I.rowC
  have hab1 : I.ab = 1 := by omega
  have hac1 : I.ac = 1 := by omega
  have hbc1 : I.bc = 1 := by omega
  unfold Incidence.mixed at hm hL
  rcases q0_one_type C hC with ⟨sc,pc,dc⟩ | ⟨sc,pc,dc⟩ | ⟨sc,pc,dc⟩
  · have hg := I.no_private_cubic (by omega)
    have hh := I.disjointAll (Or.inl sa) (by omega) (Or.inl sa) (by omega)
      (Or.inl sb) (by omega)
    have hs := I.marked_slack
    omega
  · omega
  · omega

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q1_third_owner_impossible_strong
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_total_two_impossible_strong
