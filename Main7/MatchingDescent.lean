import Main7.EdgeRecovery
import Main7.Kernel
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Main7

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private def widenColouring (φ : ProperEdgeColouring G k) : ProperEdgeColouring G (k + 1) where
  colour := fun {_v _w} h ↦ (φ.colour h).castSucc
  symmetric := fun h ↦ congrArg Fin.castSucc (φ.symmetric h)
  proper := fun h₁ h₂ hne heq ↦ φ.proper h₁ h₂ hne (Fin.castSucc_injective k heq)

private noncomputable def matchingColour {J : G.Subgraph} (hJ : J.IsMatching) :
    ProperEdgeColouring (G.deleteEdges J.edgeSetᶜ) (k + 1) := by
  classical
  refine { colour := fun {_v _w} _ ↦ Fin.last k, symmetric := ?_, proper := ?_ }
  · intro v w h
    rfl
  · intro v w z hvw hvz hne
    have h₁ : J.Adj v w := SimpleGraph.Subgraph.mem_edgeSet.mp
      (not_not.mp (SimpleGraph.deleteEdges_adj.mp hvw).2)
    have h₂ : J.Adj v z := SimpleGraph.Subgraph.mem_edgeSet.mp
      (not_not.mp (SimpleGraph.deleteEdges_adj.mp hvz).2)
    exact False.elim (hne (hJ.eq_of_adj_left h₁ h₂))

private theorem matchingColour_missing {J : G.Subgraph}
    (φ : ProperEdgeColouring (G.deleteEdges J.edgeSet) k) (hJ : J.IsMatching)
    {v w : V} (h : (G.deleteEdges J.edgeSetᶜ).Adj v w) :
    (widenColouring φ).Missing v ((matchingColour hJ).colour h) := by
  intro z hz
  exact Fin.castSucc_ne_last (φ.colour hz)

/-- 将真匹配逐边补回，统一使用一个新颜色。 -/
noncomputable def ProperEdgeColouring.restoreMatching {J : G.Subgraph}
    (φ : ProperEdgeColouring (G.deleteEdges J.edgeSet) k)
    (hJ : J.IsMatching) : ProperEdgeColouring G (k + 1) :=
  (widenColouring φ).restoreEdges (matchingColour hJ) (matchingColour_missing φ hJ)

theorem ProperEdgeColouring.restoreMatching_colour_on_retained {J : G.Subgraph}
    (φ : ProperEdgeColouring (G.deleteEdges J.edgeSet) k) (hJ : J.IsMatching)
    {v w : V} (h : (G.deleteEdges J.edgeSet).Adj v w) :
    (φ.restoreMatching hJ).colour (SimpleGraph.deleteEdges_adj.mp h).1 =
      (φ.colour h).castSucc := by
  exact (widenColouring φ).restoreEdges_colour_on_retained (matchingColour hJ)
    (matchingColour_missing φ hJ) h

theorem ProperEdgeColouring.restoreMatching_colour_on_matching {J : G.Subgraph}
    (φ : ProperEdgeColouring (G.deleteEdges J.edgeSet) k) (hJ : J.IsMatching)
    {v w : V} (h : J.Adj v w) :
    (φ.restoreMatching hJ).colour (J.adj_sub h) = Fin.last k := by
  have hr : (G.deleteEdges J.edgeSetᶜ).Adj v w :=
    SimpleGraph.deleteEdges_adj.mpr ⟨J.adj_sub h, fun hn ↦ hn (SimpleGraph.Subgraph.mem_edgeSet.mpr h)⟩
  exact (widenColouring φ).restoreEdges_colour_on_removed (matchingColour hJ)
    (matchingColour_missing φ hJ) hr

/-- 在一个真正匹配的端点恰删去唯一一个原邻点。 -/
theorem degree_deleteMatching_at [Fintype V] [DecidableEq V] {J : G.Subgraph}
    [DecidableRel G.Adj] [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (hJ : J.IsMatching) {v w : V} (h : J.Adj v w) :
    (G.deleteEdges J.edgeSet).degree v + 1 = G.degree v := by
  have hEq : (G.deleteEdges J.edgeSet).neighborFinset v = (G.neighborFinset v).erase w := by
    ext u
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj,
      SimpleGraph.Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hvu, hn⟩
      exact ⟨fun he ↦ hn (he.symm ▸ h), hvu⟩
    · rintro ⟨hne, hvu⟩
      exact ⟨hvu, fun hJu ↦ hne (hJ.eq_of_adj_left hJu h)⟩
  have hw : w ∈ G.neighborFinset v := by
    simpa only [SimpleGraph.mem_neighborFinset] using J.adj_sub h
  have hCard := Finset.card_erase_add_one hw
  simpa only [← hEq, SimpleGraph.card_neighborFinset_eq_degree] using hCard

/-- 全度点被真匹配覆盖时，删匹配后每个原顶点度数至多 \(k\)。 -/
theorem degree_deleteMatching_le [Fintype V] [DecidableEq V] {J : G.Subgraph}
    [DecidableRel G.Adj] [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (hJ : J.IsMatching) (hdeg : ∀ v, G.degree v ≤ k + 1)
    (hcover : ∀ v, G.degree v = k + 1 → v ∈ J.verts) (v : V) :
    (G.deleteEdges J.edgeSet).degree v ≤ k := by
  by_cases he : G.degree v = k + 1
  · obtain ⟨w, hw, _⟩ := hJ (hcover v he)
    have hs := degree_deleteMatching_at hJ hw
    omega
  · have hle : (G.deleteEdges J.edgeSet).degree v ≤ G.degree v :=
      SimpleGraph.degree_le_of_le (G.deleteEdges_le J.edgeSet)
    have hv := hdeg v
    omega

/-- 真匹配降阶后的不可色核仍由原图的实际边组成。 -/
theorem exists_obstruction_deleteMatching [Finite V] {J : G.Subgraph}
    (hJ : J.IsMatching) (hG : ¬ HasKColouring G (k + 1)) :
    ∃ F ≤ G.deleteEdges J.edgeSet, EdgeMinimalObstruction F k := by
  apply exists_edgeMinimalObstruction
  rintro ⟨φ⟩
  exact hG ⟨φ.restoreMatching hJ⟩

end Main7
