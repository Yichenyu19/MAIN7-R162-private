import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace Main7

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable instance edgeSetFintype (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype G.edgeSet :=
  @Subtype.fintype (Sym2 V) (fun e => e ∈ G.edgeSet) inferInstance inferInstance

def vertexCount : ℤ := Fintype.card V

def edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  G.edgeFinset.card

/-- The manuscript quantity `S(G)=2|E(G)|-6|V(G)|`, written first as the
sum of local degree defects so that later charging arguments can reuse it. -/
def defectSum (G : SimpleGraph V) [DecidableRel G.Adj] : ℤ :=
  ∑ v : V, ((G.degree v : ℤ) - 6)

omit [DecidableEq V] in
theorem defectSum_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    defectSum G = 2 * edgeCount G - 6 * vertexCount (V := V) := by
  unfold defectSum edgeCount vertexCount
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ v : V, (G.degree v : ℤ)) =
      (2 * G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum]
  simp
  ring

omit [DecidableEq V] in
theorem defectSum_even (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (defectSum G) := by
  refine ⟨edgeCount G - 3 * vertexCount (V := V), ?_⟩
  rw [defectSum_eq]
  ring

omit [DecidableEq V] in
/-- Exact arithmetic conversion used at the end of MAIN-7. -/
theorem edge_bound_of_defect_ge_four
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hS : 4 ≤ defectSum G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  rw [defectSum_eq] at hS
  omega

omit [DecidableEq V] in
/-- Conversely, a counterexample to the desired `+2` bound has `S<4`. -/
theorem defect_lt_four_of_counterexample
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbad : edgeCount G < 3 * vertexCount (V := V) + 2) :
    defectSum G < 4 := by
  rw [defectSum_eq]
  omega

omit [DecidableEq V] in
/-- Once the published baseline `S≥0` is available, parity reduces a
counterexample exactly to the two manuscript cases `S=0` and `S=2`. -/
theorem defect_zero_or_two_of_baseline_and_counterexample
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hbase : 0 ≤ defectSum G)
    (hbad : edgeCount G < 3 * vertexCount (V := V) + 2) :
    defectSum G = 0 ∨ defectSum G = 2 := by
  have hlt : defectSum G < 4 := defect_lt_four_of_counterexample G hbad
  rcases defectSum_even G with ⟨k, hk⟩
  omega

end

end Main7
