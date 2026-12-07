import Main7.RootedColourShave
import Main7.IntegerCut
import Mathlib.Combinatorics.SimpleGraph.Operations

open Finset
open Classical
open scoped BigOperators

namespace Main7.ProperEdgeColouring

variable {V : Type*} {P : SimpleGraph V} {r : ℕ}

/-- 保留当前真实色表中属于色盘 K 的原边。 -/
def retainedGraph (φ : ProperEdgeColouring P r) (K : Finset (Fin r)) : SimpleGraph V where
  Adj v w := ∃ e : P.Adj v w, φ.colour e ∈ K
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e.symm, φ.symmetric e ▸ h⟩⟩
  loopless := ⟨fun _ ⟨e, _⟩ ↦ e.ne rfl⟩

theorem retainedGraph_le (φ : ProperEdgeColouring P r) (K : Finset (Fin r)) :
    φ.retainedGraph K ≤ P := fun _ _ ⟨e, _⟩ ↦ e

@[simp]
theorem retainedGraph_univ (φ : ProperEdgeColouring P r) :
    φ.retainedGraph univ = P := by
  ext v w
  exact ⟨fun ⟨e, _⟩ ↦ e, fun e ↦ ⟨e, mem_univ _⟩⟩

/-- 未在指定点出现的保留色。 -/
noncomputable def retainedMissing (φ : ProperEdgeColouring P r) (K : Finset (Fin r)) (v : V) :
    Finset (Fin r) :=
  K.filter (φ.Missing v)

private theorem not_missing_iff (φ : ProperEdgeColouring P r) (v : V) (c : Fin r) :
    ¬ φ.Missing v c ↔ ∃ w, ∃ e : P.Adj v w, φ.colour e = c := by
  simp [Missing, not_forall]

/-- 保留图的度与保留缺色数恰好分拆整个保留色盘。 -/
theorem degree_retained_add_missing [Fintype V] (φ : ProperEdgeColouring P r)
    (K : Finset (Fin r)) (v : V) :
    (φ.retainedGraph K).degree v + (φ.retainedMissing K v).card = K.card := by
  classical
  let F := φ.retainedGraph K
  let used := K.filter fun c ↦ ¬ φ.Missing v c
  have hAdj (w : V) (hw : w ∈ F.neighborFinset v) : F.Adj v w :=
    (F.mem_neighborFinset v w).mp hw
  have hcard : (F.neighborFinset v).card = used.card := by
    apply Finset.card_bij (fun w hw ↦ φ.colour (hAdj w hw).choose)
    · intro w hw
      apply Finset.mem_filter.mpr
      refine ⟨(hAdj w hw).choose_spec, ?_⟩
      exact (not_missing_iff φ v _).2 ⟨w, (hAdj w hw).choose, rfl⟩
    · intro a ha b hb he
      by_contra hne
      exact (φ.proper (hAdj a ha).choose (hAdj b hb).choose hne) he
    · intro c hc
      obtain ⟨cK, used_c⟩ := Finset.mem_filter.mp hc
      obtain ⟨w, e, he⟩ := (not_missing_iff φ v c).1 used_c
      let hmem : w ∈ F.neighborFinset v :=
        (F.mem_neighborFinset v w).mpr ⟨e, by simpa [he] using cK⟩
      exact ⟨w, hmem, he⟩
  have hDis : Disjoint used (φ.retainedMissing K v) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    exact (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc').2
  have hUn : used ∪ φ.retainedMissing K v = K := by
    ext c
    by_cases hc : φ.Missing v c <;> simp [used, retainedMissing, hc]
  calc
    (φ.retainedGraph K).degree v + (φ.retainedMissing K v).card =
        used.card + (φ.retainedMissing K v).card := by rw [← hcard]; rfl
    _ = K.card := by rw [← Finset.card_union_of_disjoint hDis, hUn]

variable {G : SimpleGraph V} {x y : V}

/-- 保留原删边根，同时按指定色盘保留原色表中的边。 -/
def rootedRetention
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (K : Finset (Fin r)) : SimpleGraph V :=
  φ.retainedGraph K ⊔ SimpleGraph.edge x y

/-- 当两个根端均在岸内时，单根边对每点的岸内关联贡献。 -/
theorem neighboursIn_root_edge [DecidableRel (SimpleGraph.edge x y).Adj]
    {U : Finset V} (hne : x ≠ y) (hx : x ∈ U) (hy : y ∈ U)
    (v : V) :
    neighboursIn (SimpleGraph.edge x y) U v =
      if v = x ∨ v = y then (1 : ℤ) else 0 := by
  classical
  by_cases hvx : v = x
  · subst v
    have hadj (w : V) : (SimpleGraph.edge x y).Adj x w ↔ w = y := by
      rw [SimpleGraph.edge_adj]
      constructor
      · rintro ⟨⟨_, hw⟩ | ⟨h, _⟩, _⟩
        · exact hw
        · exact (hne h).elim
      · rintro rfl
        exact ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    simp [neighboursIn, hadj, hy]
  · by_cases hvy : v = y
    · subst v
      have hadj (w : V) : (SimpleGraph.edge x y).Adj y w ↔ w = x := by
        rw [SimpleGraph.edge_adj]
        constructor
        · rintro ⟨⟨h, _⟩ | ⟨_, hw⟩, _⟩
          · exact (hne h.symm).elim
          · exact hw
        · rintro rfl
          exact ⟨Or.inr ⟨rfl, rfl⟩, Ne.symm hne⟩
      simp [neighboursIn, hadj, hx]
    · simp [neighboursIn, SimpleGraph.edge_adj, hvx, hvy]

private theorem edge_degree_by_endpoint [Fintype V] (hne : x ≠ y) (v : V) :
    (SimpleGraph.edge x y).degree v = if v = x ∨ v = y then 1 else 0 := by
  classical
  have h := neighboursIn_root_edge (U := (univ : Finset V)) hne (mem_univ x) (mem_univ y) v
  rw [neighboursIn_univ] at h
  by_cases hxy : v = x ∨ v = y <;> simp [hxy] at h ⊢ <;> exact_mod_cast h

/-- 加回真实根边只增加两个根端的度。 -/
theorem degree_rootedRetention_add_missing [Fintype V]
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (K : Finset (Fin r)) (hxy : G.Adj x y) (v : V) :
    (φ.rootedRetention K).degree v + (φ.retainedMissing K v).card =
      K.card + if v = x ∨ v = y then 1 else 0 := by
  classical
  have hNot : ¬ (φ.retainedGraph K).Adj x y := by
    intro h
    exact (SimpleGraph.deleteEdges_adj.mp (φ.retainedGraph_le K h)).2 (Set.mem_singleton _)
  have hDis : Disjoint (φ.retainedGraph K) (SimpleGraph.edge x y) :=
    ((φ.retainedGraph K).disjoint_edge).2 hNot
  have hSplit : (φ.rootedRetention K).degree v =
      (φ.retainedGraph K).degree v + (SimpleGraph.edge x y).degree v := by
    unfold rootedRetention
    simp only [SimpleGraph.degree, SimpleGraph.neighborFinset_sup]
    exact Finset.card_union_of_disjoint (SimpleGraph.disjoint_neighborFinset_of_disjoint _ _ v hDis)
  rw [hSplit, edge_degree_by_endpoint hxy.ne]
  have hBase := φ.degree_retained_add_missing K v
  omega

/-- R19 最大度合同，必要性和充分性都由两个真实根端的保留缺色决定。 -/
theorem rootedRetention_degree_bound_iff [Fintype V]
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (K : Finset (Fin r)) (hxy : G.Adj x y) :
    (∀ v, (φ.rootedRetention K).degree v ≤ K.card) ↔
      (φ.retainedMissing K x).Nonempty ∧ (φ.retainedMissing K y).Nonempty := by
  classical
  constructor
  · intro hb
    refine ⟨Finset.card_pos.mp ?_, Finset.card_pos.mp ?_⟩
    · have h := φ.degree_rootedRetention_add_missing K hxy x
      simp at h
      have hx := hb x
      omega
    · have h := φ.degree_rootedRetention_add_missing K hxy y
      simp at h
      have hy := hb y
      omega
  · rintro ⟨hx, hy⟩ v
    have h := φ.degree_rootedRetention_add_missing K hxy v
    by_cases hvx : v = x
    · subst v
      simp at h
      have hp := Finset.card_pos.mpr hx
      omega
    · by_cases hvy : v = y
      · subst v
        simp at h
        have hp := Finset.card_pos.mpr hy
        omega
      · simp [hvx, hvy] at h
        omega

end Main7.ProperEdgeColouring

