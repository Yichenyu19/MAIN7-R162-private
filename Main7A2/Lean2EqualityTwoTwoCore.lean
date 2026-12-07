import Main7A2.CollabR1PairRigidityCore

open Finset

namespace Main7A2.Lean2Equality
variable {W : Type*} [DecidableEq W]

/-- Two cubic rows of size three and a disjoint quartic-pair row
of size three inside eight full vertices must share a cubic support. -/
theorem two_cubic_rows_intersect (Q X Z A : Finset W)
    (hq : Q.card=8) (hx : X.card=3) (hz : Z.card=3) (ha : A.card=3)
    (hxq : X⊆Q) (hzq : Z⊆Q) (haq : A⊆Q)
    (hxa : Disjoint X A) (hza : Disjoint Z A) :
    (X∩Z).Nonempty := by
  by_contra hn
  have hdis : Disjoint X Z := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact hn ⟨w,mem_inter.mpr ⟨hw,hw'⟩⟩
  have hsub : (X∪Z)∪A⊆Q := union_subset (union_subset hxq hzq) haq
  have h := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hxa,hza⟩),
    card_union_of_disjoint hdis,hx,hz,ha,hq] at h
  omega

/-- Once a shared cubic support is found, the triangle exclusion
pushes its full-neighbour row into the three-element quartic row.
VAL demands four full neighbours, a contradiction. -/
theorem two_cubic_pair_capacity_impossible (Q X Z A R : Finset W)
    (ha : A.card=3) (hr : 4≤R.card)
    (hR : R⊆Q) (hcover : Q⊆X∪Z∪A)
    (hRX : Disjoint R X) (hRZ : Disjoint R Z) : False := by
  have hsub : R⊆A := by
    intro w hw
    rcases mem_union.mp (hcover (hR hw)) with h|h
    · rcases mem_union.mp h with hx|hz
      · exact False.elim (disjoint_left.mp hRX hw hx)
      · exact False.elim (disjoint_left.mp hRZ hw hz)
    · exact h
  have h := card_le_card hsub
  omega

/-- A four-element low layer with paired quartics and at least one
cubic has only the two even profiles. Both terminal clauses must
be proved on the same graph; no order restriction is needed. -/
theorem four_low_terminal (a b : Nat) (ha : 0<a) (h : a+b=4)
    (heven : b%2=0)
    (h22 : a=2 → b=2 → False)
    (h40 : a=4 → b=0 → False) : False := by
  rcases Main7A2.Collab.R1Equality.paired_equality_profiles a b ha h heven with h'|h'
  · exact h22 h'.1 h'.2
  · exact h40 h'.1 h'.2

end Main7A2.Lean2Equality
#print axioms Main7A2.Lean2Equality.two_cubic_rows_intersect
#print axioms Main7A2.Lean2Equality.two_cubic_pair_capacity_impossible
#print axioms Main7A2.Lean2Equality.four_low_terminal
