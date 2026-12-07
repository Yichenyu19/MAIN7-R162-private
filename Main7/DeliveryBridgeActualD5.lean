import Main7.DeliveryBridgeD5
import Main7.DeliveryBridgeHall

open Finset
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev degreeVertices (G : SimpleGraph V) [DecidableRel G.Adj] (i : ℕ) : Finset V :=
  univ.filter (fun v ↦ G.degree v = i)

theorem SevenCritical.defect_eq_full_minus_five (hG : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    defectSum G = ((degreeVertices G 7).card : ℤ) - ((degreeVertices G 5).card : ℤ) := by
  unfold defectSum degreeVertices
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum]
  change _ = (∑ v with G.degree v = 7, (1 : ℤ)) - ∑ v with G.degree v = 5, (1 : ℤ)
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hcap := hG.max_degree_le v
  have hlow := hmin v
  by_cases h7 : G.degree v = 7
  · have h5 : G.degree v ≠ 5 := by omega
    simp [h5, h7]
  · by_cases h5 : G.degree v = 5
    · simp [h5, h7]
    · simp only [h5, h7, ite_false, sub_zero]
      omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- 匹配最多删去两枚物理邻点中的一个。 -/
theorem retains_one_of_two_legs {J : G.Subgraph} (hJ : J.IsMatching)
    {q x y : V} (hxy : x ≠ y) (hqx : G.Adj q x) (hqy : G.Adj q y) :
    (G.deleteEdges J.edgeSet).Adj q x ∨ (G.deleteEdges J.edgeSet).Adj q y := by
  by_contra! hh
  have hx : J.Adj q x := SimpleGraph.Subgraph.mem_edgeSet.mp
    (by by_contra hi; exact hh.1 (SimpleGraph.deleteEdges_adj.mpr ⟨hqx, hi⟩))
  have hy : J.Adj q y := SimpleGraph.Subgraph.mem_edgeSet.mp
    (by by_contra hi; exact hh.2 (SimpleGraph.deleteEdges_adj.mpr ⟨hqy, hi⟩))
  exact hxy (hJ.eq_of_adj_left hx hy)

/-- 余图中的每条付款边以实际七度点为源、实际五度点为终点。 -/
def d5RetainedSupports (G : SimpleGraph V) [DecidableRel G.Adj] (J : G.Subgraph)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj] (v : ↥(degreeVertices G 5)) :
    Finset ↥(degreeVertices G 7) :=
  univ.filter (fun q ↦ (G.deleteEdges J.edgeSet).Adj (q : V) (v : V))

/-- 六名亏损主人时，只需每个七点在原图具有两枚不同的五腿。
满配和真实六临界密度负责余下的降阶与原图复色。 -/
theorem no_sevenCritical_of_min_five_perfect_scaled_charge
    (hG : SevenCritical G) {J : G.Subgraph} (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) (hS : defectSum G = 2) (q : ℕ)
    (hQ : (degreeVertices G 7).card ≤ q)
    (B : Finset ↥(degreeVertices G 5))
    (charge : ↥(degreeVertices G 5) → ℚ)
    (flow : ↥(degreeVertices G 5) → ↥(degreeVertices G 7) → ℕ)
    (hpositive : ∀ v, 0 < charge v)
    (hcharge : ∀ v ∈ B, 1 / 3 ≤ charge v)
    (htotal : (∑ v, charge v) ≤ 2)
    (honly : ∀ v u, u ∉ d5RetainedSupports G J v → flow v u = 0)
    (hrow : ∀ v, 12 ≤ (∑ u, flow v u) + (if v ∈ B then 2 else 0))
    (hcol : ∀ u, (∑ v, flow v u) ≤ 12)
    (hsat : (∀ v, v ∈ B) → (degreeVertices G 5).card = 6 →
      ∀ u : ↥(degreeVertices G 7), ∃ x y : ↥(degreeVertices G 5),
        x ≠ y ∧ G.Adj (u : V) (x : V) ∧ G.Adj (u : V) (y : V))
    (density : ∀ (F : SimpleGraph V), ∀ [Fintype F.support],
      SmallSixCriticalDensity F.support q) :
    False := by
  classical
  have hcapacity : Fintype.card ↥(degreeVertices G 5) ≤ Fintype.card ↥(degreeVertices G 7) := by
    have h := hG.defect_eq_full_minus_five hmin
    rw [hS] at h
    simp only [Fintype.card_coe]
    omega
  have hcover (hB : ∀ v : ↥(degreeVertices G 5), v ∈ B)
      (h6 : Fintype.card ↥(degreeVertices G 5) = 6) :
      Fintype.card ↥(degreeVertices G 5) ≤ Fintype.card ↥(degreeVertices G 7) ∧
        ∀ u, ∃ v, u ∈ d5RetainedSupports G J v := by
    refine ⟨hcapacity, fun u ↦ ?_⟩
    obtain ⟨x, y, hxy, hx, hy⟩ := hsat hB (by simpa only [Fintype.card_coe] using h6) u
    rcases retains_one_of_two_legs hJ.1 (fun he ↦ hxy (Subtype.ext he)) hx hy with he | he
    · exact ⟨x, Finset.mem_filter.mpr ⟨mem_univ _, he⟩⟩
    · exact ⟨y, Finset.mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨f, hinj, hmem⟩ := exists_distinct_payment_of_two_unit_charge
    (d5RetainedSupports G J) flow (· ∈ B) charge hpositive hcharge htotal honly hrow hcol hcover
  have hedge (v : ↥(degreeVertices G 5)) : (G.deleteEdges J.edgeSet).Adj
      (f v : V) (v : V) := (Finset.mem_filter.mp (hmem v)).2
  exact no_sevenCritical_of_min_five_perfect_payment hG hJ hmin hS.le q hQ
    f hinj hedge density

end Main7

