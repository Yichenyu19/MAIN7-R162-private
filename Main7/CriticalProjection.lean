import Main7.FanAdjacency
import Main7.FullStar
import Main7.PaletteProjection

open Finset
open Classical

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V] {F H : SimpleGraph V}
variable {k : ℕ}

omit [DecidableEq V] in
/-- 不可色图必有一条实际边。 -/
theorem exists_edge_of_uncolourable (hF : ¬ HasKColouring F k) : ∃ v w, F.Adj v w := by
  by_contra! hn
  exact hF ⟨{ colour := fun {_ _} e ↦ (hn _ _ e).elim
              symmetric := fun e ↦ (hn _ _ e).elim
              proper := fun e _ _ ↦ (hn _ _ e).elim }⟩

/-- 真核的度上界由 VAL 变成取到的最大度。 -/
theorem EdgeMinimalObstruction.has_nonisolated_full_vertex [DecidableRel F.Adj]
    (hF : EdgeMinimalObstruction F k) (hcap : ∀ v, F.degree v ≤ k) :
    ∃ v, F.degree v = k ∧ ∃ w, F.Adj v w := by
  obtain ⟨x, r, hxr⟩ := exists_edge_of_uncolourable hF.uncolourable
  let S := (F.neighborFinset x).filter (fun v ↦ F.degree v = k ∧ v ≠ r)
  have hAdj : k + 1 ≤ F.degree r + S.card := hF.vizing_adjacency hcap hxr
  have hpos : 0 < S.card := by have hr := hcap r; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_filter.mp hv).2.1,
    x, ((F.mem_neighborFinset x v).mp (Finset.mem_filter.mp hv).1).symm⟩

/-- 真核中满度集合至少有三点，因一个满度点还有两个不同满度邻点。 -/
theorem EdgeMinimalObstruction.three_full_candidates [DecidableRel F.Adj]
    (hF : EdgeMinimalObstruction F k) (hcap : ∀ v, F.degree v ≤ k)
    (S : Finset V) (hS : ∀ v, F.degree v = k → v ∈ S) : 3 ≤ S.card := by
  obtain ⟨v, hv, hpos⟩ := hF.has_nonisolated_full_vertex hcap
  let L := (F.neighborFinset v).filter (fun w ↦ F.degree w = k)
  have htwo : 2 ≤ L.card := hF.two_full_neighbours_of_nonisolated hcap hpos
  have hnot : v ∉ L := by simp [L]
  have hsub : insert v L ⊆ S := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hw
    · simpa only [hwv] using hS v hv
    · exact hS w (Finset.mem_filter.mp hw).2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at hc
  omega

/-- 在真核中用满点必留星和 VAL 安全缩小整个候选集。 -/
theorem EdgeMinimalObstruction.survives_star_peeling [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hF : EdgeMinimalObstruction F k) (hFH : F ≤ H)
    (hcap : ∀ v, H.degree v ≤ k) (S : Finset V) (hS : ∀ v, F.degree v = k → v ∈ S) :
    ∀ u, F.degree u = k →
      u ∈ S ∧ ∀ v, H.Adj u v → 2 ≤ (candidateNeighbours H S v).card := by
  have hFcap (v : V) : F.degree v ≤ k := (SimpleGraph.degree_le_of_le hFH).trans (hcap v)
  apply fullVertices_survive_forced_star_peeling hFH hcap S hS (fun _ ↦ 2)
  intro u v huv
  have eq : candidateNeighbours F (univ.filter fun z ↦ F.degree z = k) v =
      (F.neighborFinset v).filter (fun z ↦ F.degree z = k) := by
    ext z
    simp [candidateNeighbours, and_comm]
  rw [eq]
  exact hF.two_full_neighbours_of_nonisolated hFcap ⟨u, huv.symm⟩


/-- 非满邻点消耗候选满邻容量。若上下界相合，则每个候选邻点都实际满度。 -/
theorem EdgeMinimalObstruction.saturates_candidate_star [DecidableRel F.Adj]
    [DecidableRel H.Adj] (hF : EdgeMinimalObstruction F k) (hFH : F ≤ H)
    (hcap : ∀ z, H.degree z ≤ k) (Q : Finset V)
    (hQ : ∀ z, F.degree z = k → z ∈ Q) {v w : V} {t : ℕ}
    (hv : F.degree v = k) (he : H.Adj v w) (hlow : H.degree w + t ≤ k + 1)
    (hlimit : (candidateNeighbours H Q v).card ≤ t) :
    (candidateNeighbours H Q v).card = t ∧
    ∀ z ∈ candidateNeighbours H Q v, F.degree z = k := by
  have capF (z : V) : F.degree z ≤ k :=
    (SimpleGraph.degree_le_of_le hFH).trans (hcap z)
  have hkeep := retains_star_of_degree_eq hFH hv (hcap v) he
  let L := (F.neighborFinset v).filter (fun z ↦ F.degree z = k ∧ z ≠ w)
  have hadj : k + 1 ≤ F.degree w + L.card := hF.vizing_adjacency capF hkeep
  have hdeg : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
  have hneed : t ≤ L.card := by omega
  have hsub : L ⊆ candidateNeighbours H Q v := by
    intro z hz
    obtain ⟨hne, hf, _⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hQ z hf, hFH ((F.mem_neighborFinset v z).mp hne)⟩
  have hback : (candidateNeighbours H Q v).card ≤ L.card := hlimit.trans hneed
  have heq := Finset.eq_of_subset_of_card_le hsub hback
  have hexact : (candidateNeighbours H Q v).card = t := by
    rw [heq] at hneed
    omega
  refine ⟨hexact, fun z hz ↦ ?_⟩
  rw [← heq] at hz
  exact (Finset.mem_filter.mp hz).2.1

/-- 任意色盘降阶后的物理真核取到保留色盘大小，并含原根。
原根以外的边与原根均可在真核内连通。 -/
theorem exists_full_rooted_obstruction_keep_palette [DecidableRel H.Adj] {x y : V} {r : ℕ}
    (φ : ProperEdgeColouring (H.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hH : ¬ HasKColouring H r) (hxy : H.Adj x y) (K : Finset (Fin r))
    (hx : (φ.retainedMissing K x).Nonempty) (hy : (φ.retainedMissing K y).Nonempty) :
    ∃ F ≤ φ.rootedRetention K, EdgeMinimalObstruction F K.card ∧ F.Adj x y ∧
      (∀ v, F.degree v ≤ K.card) ∧ (∃ v, F.degree v = K.card) ∧
      (∀ {a b}, F.Adj a b → F.Reachable x a) := by
  obtain ⟨hcap, F, hFle, hF, hroot⟩ := exists_rooted_obstruction_keep_palette φ hH hxy K hx hy
  have hdeg (v : V) : F.degree v ≤ K.card :=
    (SimpleGraph.degree_le_of_le hFle).trans (hcap v)
  exact ⟨F, hFle, hF, hroot, hdeg, (hF.has_nonisolated_full_vertex hdeg).imp (fun _ h ↦ h.1),
    fun h ↦ hF.reachable_of_edges hroot h⟩

end Main7

