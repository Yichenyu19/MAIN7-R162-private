import Main7.Kempe
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Main7.ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- 一个真实双色子图中的顶点至多有两个邻点。 -/
theorem twoColour_degree_le_two (φ : ProperEdgeColouring G k) (a b : Fin k) (v : V)
    [Fintype ((φ.twoColour a b).neighborSet v)] : (φ.twoColour a b).degree v ≤ 2 := by
  classical
  let H := φ.twoColour a b
  have witness (u : H.neighborSet v) : ∃ h : G.Adj v (u : V),
      φ.colour h = a ∨ φ.colour h = b := u.property
  let c : H.neighborSet v → ({a,b} : Finset (Fin k)) := fun u ↦
    ⟨φ.colour (Classical.choose (witness u)), by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        Classical.choose_spec (witness u)⟩
  have hc : Function.Injective c := by
    intro u w h
    apply Subtype.ext
    by_contra hne
    exact φ.proper (Classical.choose (witness u)) (Classical.choose (witness w)) hne
      (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective c hc
  have htwo : Fintype.card ↥({a,b} : Finset (Fin k)) ≤ 2 := by
    rw [Fintype.card_coe]
    exact Finset.card_le_two
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact hcard.trans htwo

/-- 有限连通图若最大度至多二，则至多有两个一次顶点。 -/
theorem connected_card_degree_one_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hc : H.Connected)
    (hdeg : ∀ v, H.degree v ≤ 2) :
    (Finset.univ.filter fun v ↦ H.degree v = 1).card ≤ 2 := by
  classical
  let ends := Finset.univ.filter fun v ↦ H.degree v = 1
  have hsum' : ∑ v ∈ ends, (2 - H.degree v) = ends.card := by
    calc
      ∑ v ∈ ends, (2 - H.degree v) = ∑ _v ∈ ends, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v hv
        have hd : H.degree v = 1 := (Finset.mem_filter.mp hv).2
        simp [hd]
      _ = ends.card := by simp
  have hsub : ends.card ≤ ∑ v, (2 - H.degree v) := by
    rw [← hsum']
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have htotal :
      (∑ v, (2 - H.degree v)) + (∑ v, H.degree v) = 2 * Fintype.card W := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ v, ((2 - H.degree v) + H.degree v) = ∑ _v : W, 2 := by
        apply Finset.sum_congr rfl
        intro v _
        exact Nat.sub_add_cancel (hdeg v)
      _ = 2 * Fintype.card W := by simp [Nat.mul_comm]
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hlarge : Fintype.card W ≤ H.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using
      hc.card_vert_le_card_edgeSet_add_one
  change ends.card ≤ 2
  omega

/-- 在原图的任意实际双色分量中，至多有两个一次顶点。 -/
theorem kempe_component_card_degree_one [Fintype V]
    (φ : ProperEdgeColouring G k) (a b : Fin k)
    (C : (φ.twoColour a b).ConnectedComponent)
    [Fintype C] [DecidableEq C] [DecidableRel C.toSimpleGraph.Adj] :
    (Finset.univ.filter fun v ↦ C.toSimpleGraph.degree v = 1).card ≤ 2 := by
  classical
  apply connected_card_degree_one_le_two C.toSimpleGraph C.connected_toSimpleGraph
  intro v
  let H := φ.twoColour a b
  let w : C.toSimpleGraph.neighborSet v → H.neighborSet (v : V) := fun u ↦
    ⟨(u : C), u.property⟩
  have hinj : Function.Injective w := by
    intro i j hij
    have hval : (↑(i : C) : V) = (↑(j : C) : V) :=
      congrArg (fun z : H.neighborSet (v : V) ↦ (z : V)) hij
    exact Subtype.ext (Subtype.ext hval)
  have hcard := Fintype.card_le_of_injective w hinj
  rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree] at hcard
  exact hcard.trans (φ.twoColour_degree_le_two a b (v : V))

end Main7.ProperEdgeColouring


