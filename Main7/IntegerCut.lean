import Main7.Basic

open Finset
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Number of actual neighbours of a vertex in a specified finite set. -/
def neighboursIn (s : Finset V) (v : V) : ℤ :=
  ∑ w ∈ s, if H.Adj v w then 1 else 0

/-- Each physical edge crossing between disjoint sets is counted once. -/
def edgesBetween (s t : Finset V) : ℤ :=
  ∑ v ∈ s, neighboursIn H t v

theorem edgesBetween_comm (s t : Finset V) :
    edgesBetween H s t = edgesBetween H t s := by
  unfold edgesBetween neighboursIn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  exact propext ⟨fun h => h.symm, fun h => h.symm⟩

theorem neighboursIn_univ (v : V) :
    neighboursIn H univ v = (H.degree v : ℤ) := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter,
    neighboursIn, ← Finset.sum_filter]
  simp

theorem neighboursIn_sdiff_add {s t : Finset V} (hst : s ⊆ t) (v : V) :
    neighboursIn H (t \ s) v + neighboursIn H s v = neighboursIn H t v := by
  unfold neighboursIn
  exact Finset.sum_sdiff hst

theorem neighboursIn_disjoint_union {s t : Finset V} (hst : Disjoint s t) (v : V) :
    neighboursIn H (s ∪ t) v = neighboursIn H s v + neighboursIn H t v := by
  unfold neighboursIn
  exact Finset.sum_union hst

/-- The degree excess of the graph induced by the retained physical vertices. -/
def inducedExcess (k : ℤ) (s : Finset V) : ℤ :=
  ∑ v ∈ s, (neighboursIn H s v - k)

def cutPayment (k : ℤ) (u : Finset V) : ℤ :=
  (∑ v ∈ u, ((H.degree v : ℤ) - k)) + edgesBetween H u (univ \ u)

/-- The exact loss of integer degree excess on removing a physical cut side. -/
theorem inducedExcess_sdiff (k : ℤ) (u : Finset V) :
    inducedExcess H k (univ \ u) = inducedExcess H k univ - cutPayment H k u := by
  unfold inducedExcess cutPayment
  simp only [neighboursIn_univ]
  have hsum := Finset.sum_sdiff (f := fun v => (H.degree v : ℤ) - k)
    (Finset.subset_univ u)
  rw [edgesBetween_comm H u (univ \ u)]
  unfold edgesBetween
  have hkeep :
      (∑ v ∈ univ \ u, (neighboursIn H (univ \ u) v - k)) +
        (∑ v ∈ univ \ u, neighboursIn H u v) =
      ∑ v ∈ univ \ u, ((H.degree v : ℤ) - k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have h := neighboursIn_sdiff_add H (Finset.subset_univ u) v
    rw [neighboursIn_univ] at h
    omega
  omega

/-- A low vertex may stay or be removed when the removed high vertices are fixed. -/
def lowCutTerm (k : ℤ) (s i : Finset V) (v : V) : ℤ :=
  if v ∈ i then 2 * (H.degree v : ℤ) - k - neighboursIn H s v
  else neighboursIn H s v

/-- For fixed removed high vertices the optimal choices of independent low vertices
are realised simultaneously by the indicated set. This is the minimum in Appendix H. -/
theorem lowCutTerm_minimum (k : ℤ) (s l : Finset V) :
    ∃ i ⊆ l,
      (∑ v ∈ l, lowCutTerm H k s i v) =
        (∑ v ∈ l, min (neighboursIn H s v)
          (2 * (H.degree v : ℤ) - k - neighboursIn H s v)) ∧
      ∀ i' ⊆ l, (∑ v ∈ l, lowCutTerm H k s i v) ≤
        ∑ v ∈ l, lowCutTerm H k s i' v := by
  classical
  refine ⟨l.filter (fun v => 2 * (H.degree v : ℤ) - k - neighboursIn H s v ≤
    neighboursIn H s v), Finset.filter_subset _ _, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro v hv
    unfold lowCutTerm
    simp only [Finset.mem_filter]
    by_cases hv' : 2 * (H.degree v : ℤ) - k - neighboursIn H s v ≤ neighboursIn H s v
    · simp [hv, hv', min_eq_right hv']
    · simp [hv, hv', min_eq_left (le_of_not_ge hv')]
  · intro i' _
    apply Finset.sum_le_sum
    intro v hv
    unfold lowCutTerm
    simp only [Finset.mem_filter]
    by_cases hv' : 2 * (H.degree v : ℤ) - k - neighboursIn H s v ≤ neighboursIn H s v
    · simp only [hv, hv', and_self, if_true]
      split_ifs with hi'
      · exact le_rfl
      · exact hv'
    · simp only [hv, hv', and_false, if_false]
      split_ifs with hi'
      · exact le_of_not_ge hv'
      · exact le_rfl

end Main7

