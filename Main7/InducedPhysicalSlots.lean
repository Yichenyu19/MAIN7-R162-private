import Main7.PhysicalSlots

open Finset
open Classical
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V]

/-- 将真实岸内关联数还原成诱导简单图的两倍无向边数。 -/
theorem sum_neighboursIn_eq_two_induced_edges (G : SimpleGraph V) (U : Finset V) :
    (∑ v ∈ U, neighboursIn G U v) =
      2 * (((G.induce (↑U : Set V)).edgeFinset.card : ℕ) : ℤ) := by
  classical
  let H := G.induce (↑U : Set V)
  have hv (v : ↥(↑U : Set V)) : neighboursIn G U v = (H.degree v : ℤ) := by
    have hmap :
        (H.neighborFinset v).map (Function.Embedding.subtype (· ∈ (↑U : Set V))) =
          U.filter (G.Adj (v : V)) := by
      ext w
      rw [Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, (H.mem_neighborFinset v q).mp hq⟩
      · rintro ⟨hw, hadj⟩
        exact ⟨⟨w, hw⟩, (H.mem_neighborFinset v _).mpr hadj, rfl⟩
    have hcard := congrArg Finset.card hmap
    rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    unfold neighboursIn
    rw [← Finset.sum_filter]
    simp [hcard]
  rw [← Finset.sum_attach U (fun v ↦ neighboursIn G U v)]
  have hattach : U.attach = (univ : Finset ↥(↑U : Set V)) := by
    ext v
    simp
  rw [hattach]
  simp_rw [hv]
  have hsum : (∑ v, H.degree v) = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges
  rw [← Nat.cast_sum]
  exact_mod_cast hsum

namespace ProperEdgeColouring

variable {r : ℕ} {G : SimpleGraph V} {x y : V}

/-- R35 精确物理槽数，使用实际诱导图的无向边集。 -/
theorem coveredPalette_edge_count
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hxy : G.Adj x y) (U : Finset V) (hx : x ∈ U) (hy : y ∈ U)
    (C : Finset (Fin r))
    (hMissing : ∀ c ∈ C, (U.filter (φ.Missing · c)).card = 1)
    (hClosed : ∀ c ∈ C, edgesBetween (φ.retainedGraph {c}) U (univ \ U) = 0) :
    let F := univ \ C
    2 * (((G.induce (↑U : Set V)).edgeFinset.card : ℕ) : ℤ) =
      (r : ℤ) * ((U.card : ℤ) - 1) + (F.card : ℤ) + 2 -
        ∑ c ∈ F, φ.colourSlots U c := by
  have h := φ.coveredPalette_slot_count hxy U hx hy C hMissing hClosed
  dsimp only at h ⊢
  rw [sum_neighboursIn_eq_two_induced_edges] at h
  exact h

/-- 严格非紧岸给 R35 的 f+4。此定理的严格奇岸容量是输入。 -/
theorem coveredPalette_slots_ge_add_four
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hxy : G.Adj x y) (U : Finset V) (hx : x ∈ U) (hy : y ∈ U)
    (C : Finset (Fin r))
    (hMissing : ∀ c ∈ C, (U.filter (φ.Missing · c)).card = 1)
    (hClosed : ∀ c ∈ C, edgesBetween (φ.retainedGraph {c}) U (univ \ U) = 0)
    (hStrict : 2 * (((G.induce (↑U : Set V)).edgeFinset.card : ℕ) : ℤ) ≤
      (r : ℤ) * ((U.card : ℤ) - 1) - 2) :
    ((univ \ C).card : ℤ) + 4 ≤ ∑ c ∈ univ \ C, φ.colourSlots U c := by
  have h := φ.coveredPalette_edge_count hxy U hx hy C hMissing hClosed
  dsimp only at h
  omega

end ProperEdgeColouring

end Main7

