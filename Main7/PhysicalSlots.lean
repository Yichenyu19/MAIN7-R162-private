import Main7.RootedRetention

open Finset
open Classical
open scoped BigOperators

namespace Main7.ProperEdgeColouring

variable {V : Type*} [Fintype V]
variable {P : SimpleGraph V} {r : ℕ}

/-- 实际自由槽由岸内缺色和真实单色跨边组成。两类资源分别计数。 -/
noncomputable def colourSlots (φ : ProperEdgeColouring P r) (U : Finset V) (c : Fin r) : ℤ :=
  ((U.filter (φ.Missing · c)).card : ℤ) +
    edgesBetween (φ.retainedGraph {c}) U (univ \ U)

/-- 单色匹配在岸上的度账，右边计偶数关联端。 -/
theorem colourSlots_add_internal (φ : ProperEdgeColouring P r) (U : Finset V) (c : Fin r) :
    φ.colourSlots U c + (∑ v ∈ U, neighboursIn (φ.retainedGraph {c}) U v) = U.card := by
  classical
  let A := φ.retainedGraph {c}
  have hpoint (v : V) : (A.degree v : ℤ) + (if φ.Missing v c then 1 else 0 : ℤ) = 1 := by
    have h := φ.degree_retained_add_missing {c} v
    have hM : φ.retainedMissing {c} v = if φ.Missing v c then {c} else ∅ := by
      ext d
      by_cases hd : d = c
      · subst d
        by_cases hm : φ.Missing v c <;> simp [retainedMissing, hm]
      · by_cases hm : φ.Missing v c <;> simp [retainedMissing, hm, hd]
    rw [hM] at h
    by_cases hMiss : φ.Missing v c <;> simp [A, hMiss] at h ⊢ <;> exact_mod_cast h
  have hsplit (v : V) : neighboursIn A (univ \ U) v + neighboursIn A U v =
      (A.degree v : ℤ) := by
    simpa only [neighboursIn_univ] using neighboursIn_sdiff_add A (subset_univ U) v
  have hmissing : ((U.filter (φ.Missing · c)).card : ℤ) =
      ∑ v ∈ U, if φ.Missing v c then 1 else 0 := by
    rw [← Finset.sum_filter]
    simp
  change ((U.filter (φ.Missing · c)).card : ℤ) +
      edgesBetween A U (univ \ U) + ∑ v ∈ U, neighboursIn A U v = U.card
  rw [hmissing, edgesBetween, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    (∑ v ∈ U, ((if φ.Missing v c then 1 else 0) + neighboursIn A (univ \ U) v +
        neighboursIn A U v)) = ∑ _v ∈ U, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro v _
      have hp := hpoint v
      have hs := hsplit v
      omega
    _ = U.card := by simp

theorem neighboursIn_retained_partition (φ : ProperEdgeColouring P r)
    (U : Finset V) (K : Finset (Fin r)) (v : V) :
    neighboursIn (φ.retainedGraph K) U v =
      ∑ c ∈ K, neighboursIn (φ.retainedGraph {c}) U v := by
  classical
  unfold neighboursIn
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hAdj : P.Adj v w
  · have hRet (L : Finset (Fin r)) :
        (φ.retainedGraph L).Adj v w ↔ φ.colour hAdj ∈ L :=
      ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨hAdj, hm⟩⟩
    simp only [hRet, Finset.mem_singleton, Finset.sum_ite_eq]
  · simp [retainedGraph, hAdj]

variable {G : SimpleGraph V} {x y : V}

theorem rootedRetention_univ (φ : ProperEdgeColouring (G.deleteEdges
    ({s(x, y)} : Set (Sym2 V))) r) (hxy : G.Adj x y) :
    φ.rootedRetention univ = G := by
  unfold rootedRetention
  rw [retainedGraph_univ]
  apply le_antisymm (sup_le (G.deleteEdges_le _) ((SimpleGraph.edge_le_iff (G := G) (v := x) (w := y)).mpr (Or.inr hxy)))
  intro v w h
  change (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).Adj v w ∨
    (SimpleGraph.edge x y).Adj v w
  by_cases hroot : s(v, w) ∈ ({s(x, y)} : Set (Sym2 V))
  · right
    rw [SimpleGraph.adj_edge]
    exact ⟨(Set.mem_singleton_iff.mp hroot).symm, h.ne⟩
  · exact Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨h, hroot⟩)

private theorem neighboursIn_disjoint_sup {A B : SimpleGraph V}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel (A ⊔ B).Adj] (h : Disjoint A B)
    (U : Finset V) (v : V) :
    neighboursIn (A ⊔ B) U v = neighboursIn A U v + neighboursIn B U v := by
  classical
  unfold neighboursIn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  have hd : ¬ (A.Adj v w ∧ B.Adj v w) := by
    intro hp
    have hab : (A ⊓ B).Adj v w := hp
    rw [h.eq_bot] at hab
    exact (SimpleGraph.bot_adj _ _).mp hab
  by_cases ha : A.Adj v w <;> by_cases hb : B.Adj v w
  · exact (hd ⟨ha, hb⟩).elim
  · simp [SimpleGraph.sup_adj, ha, hb]
  · simp [SimpleGraph.sup_adj, ha, hb]
  · simp [SimpleGraph.sup_adj, ha, hb]

private theorem sum_neighboursIn_single_edge {U : Finset V} (hxy : x ≠ y)
    (hx : x ∈ U) (hy : y ∈ U) :
    (∑ v ∈ U, neighboursIn (SimpleGraph.edge x y) U v) = (2 : ℤ) := by
  classical
  have hpoint (v : V) :
      neighboursIn (SimpleGraph.edge x y) U v =
      (if v = x then 1 else 0 : ℤ) + (if v = y then 1 else 0 : ℤ) := by
    rw [neighboursIn_root_edge hxy hx hy]
    by_cases hvx : v = x
    · simp [hvx, hxy]
    · simp [hvx]
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp [hx, hy]

/-- R35的物理槽恒等式。岸内各捕获色恰缺一次且不跨岸，根边保留在岸内。
左侧为岸内真实边的两倍关联数。 -/
theorem coveredPalette_slot_count
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hxy : G.Adj x y) (U : Finset V) (hx : x ∈ U) (hy : y ∈ U)
    (C : Finset (Fin r))
    (hMissing : ∀ c ∈ C, (U.filter (φ.Missing · c)).card = 1)
    (hClosed : ∀ c ∈ C, edgesBetween (φ.retainedGraph {c}) U (univ \ U) = 0) :
    let F := univ \ C
    (∑ v ∈ U, neighboursIn G U v) =
      (r : ℤ) * ((U.card : ℤ) - 1) + (F.card : ℤ) + 2 -
        ∑ c ∈ F, φ.colourSlots U c := by
  classical
  dsimp only
  let F := univ \ C
  let inside (c : Fin r) : ℤ := ∑ v ∈ U, neighboursIn (φ.retainedGraph {c}) U v
  have hDis : Disjoint (φ.retainedGraph univ) (SimpleGraph.edge x y) := by
    apply ((φ.retainedGraph univ).disjoint_edge).2
    intro h
    exact (SimpleGraph.deleteEdges_adj.mp (φ.retainedGraph_le univ h)).2 (Set.mem_singleton _)
  have hG : (∑ v ∈ U, neighboursIn G U v) = (∑ c, inside c) + 2 := by
    rw [← φ.rootedRetention_univ hxy]
    have he (v : V) : neighboursIn (φ.rootedRetention univ) U v =
        neighboursIn (φ.retainedGraph univ) U v + neighboursIn (SimpleGraph.edge x y) U v :=
      @neighboursIn_disjoint_sup V _ (φ.retainedGraph univ) (SimpleGraph.edge x y) _ _
        (fun a b ↦ Classical.propDecidable ((φ.rootedRetention univ).Adj a b)) hDis U v
    simp_rw [he, Finset.sum_add_distrib]
    rw [sum_neighboursIn_single_edge hxy.ne hx hy]
    simp_rw [φ.neighboursIn_retained_partition U univ]
    rw [Finset.sum_comm]
  have hpart : (∑ c ∈ F, inside c) + (∑ c ∈ C, inside c) = ∑ c, inside c :=
    Finset.sum_sdiff (Finset.subset_univ C)
  have hC : (∑ c ∈ C, inside c) = (C.card : ℤ) * ((U.card : ℤ) - 1) := by
    calc
      (∑ c ∈ C, inside c) = ∑ _c ∈ C, ((U.card : ℤ) - 1) := by
        apply Finset.sum_congr rfl
        intro c hc
        have hm := φ.colourSlots_add_internal U c
        simp [colourSlots, hMissing c hc, hClosed c hc] at hm
        change (1 : ℤ) + inside c = U.card at hm
        omega
      _ = _ := by simp; ring
  have hF : (∑ c ∈ F, inside c) = (F.card : ℤ) * (U.card : ℤ) -
      ∑ c ∈ F, φ.colourSlots U c := by
    calc
      (∑ c ∈ F, inside c) = ∑ c ∈ F, ((U.card : ℤ) - φ.colourSlots U c) := by
        apply Finset.sum_congr rfl
        intro c _
        have h := φ.colourSlots_add_internal U c
        change φ.colourSlots U c + inside c = U.card at h
        omega
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hr : (F.card : ℤ) + (C.card : ℤ) = (r : ℤ) := by
    have h : F.card + C.card = r := by
      simpa [F] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
    exact_mod_cast h
  rw [hG, ← hpart, hC, hF]
  change (F.card : ℤ) * (U.card : ℤ) - (∑ c ∈ F, φ.colourSlots U c) +
    (C.card : ℤ) * ((U.card : ℤ) - 1) + 2 =
      (r : ℤ) * ((U.card : ℤ) - 1) + (F.card : ℤ) + 2 - ∑ c ∈ F, φ.colourSlots U c
  rw [← hr]
  ring

end Main7.ProperEdgeColouring

