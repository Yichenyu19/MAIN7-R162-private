import Main7.MatchingDescent

namespace Main7
namespace ProperEdgeColouring

variable {V : Type*} {G H : SimpleGraph V} {k : ℕ}

def relabelColouring (φ : ProperEdgeColouring H k) (p : Equiv.Perm (Fin k)) :
    ProperEdgeColouring H k where
  colour := fun {_ _} h ↦ p (φ.colour h)
  symmetric := fun h ↦ congrArg p (φ.symmetric h)
  proper := fun h₁ h₂ hne eq ↦ φ.proper h₁ h₂ hne (p.injective eq)

/-- 颜色类使用的边是原图中的真实匹配。 -/
def colourMatching (φ : ProperEdgeColouring H k) (c : Fin k) (hHG : H ≤ G) :
    G.Subgraph where
  verts := {v | ∃ w, ∃ e : H.Adj v w, φ.colour e = c}
  Adj v w := ∃ e : H.Adj v w, φ.colour e = c
  adj_sub := fun ⟨e, _⟩ ↦ hHG e
  edge_vert := fun ⟨e, h⟩ ↦ ⟨_, e, h⟩
  symm := ⟨fun _ _ ⟨e, h⟩ ↦ ⟨e.symm, (φ.symmetric e) ▸ h⟩⟩

theorem colourMatching_isMatching (φ : ProperEdgeColouring H k) (c : Fin k)
    (hHG : H ≤ G) : (φ.colourMatching c hHG).IsMatching := by
  rintro v ⟨w, e, he⟩
  refine ⟨w, ⟨e, he⟩, ?_⟩
  rintro u ⟨e', he'⟩
  by_contra hne
  exact (φ.proper e' e hne) (he'.trans he.symm)

/-- 从原表限制至无最后一色的真实子图，再缩小色盘。 -/
def restrictWithoutLast {F : SimpleGraph V} (φ : ProperEdgeColouring H (k + 1))
    (hFH : F ≤ H)
    (avoids : ∀ {v w} (e : F.Adj v w), φ.colour (hFH e) ≠ Fin.last k) :
    ProperEdgeColouring F k where
  colour := fun {_ _} e ↦ (φ.colour (hFH e)).castPred (avoids e)
  symmetric := by
    intro v w e
    apply Fin.ext
    exact congrArg (fun i : Fin (k + 1) ↦ i.val) (φ.symmetric (hFH e))
  proper := by
    intro v w z e f hne eq
    apply φ.proper (hFH e) (hFH f) hne
    apply Fin.ext
    exact congrArg (fun i : Fin k ↦ i.val) eq

end ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private theorem residual_root_colourable {x y : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) (k + 1)) :
    let J := φ.colourMatching (Fin.last k) (G.deleteEdges_le _)
    HasKColouring ((G.deleteEdges J.edgeSet).deleteEdges ({s(x, y)} : Set (Sym2 V))) k := by
  dsimp only
  let J := φ.colourMatching (Fin.last k) (G.deleteEdges_le _)
  let R : SimpleGraph V := (G.deleteEdges J.edgeSet).deleteEdges ({s(x, y)} : Set (Sym2 V))
  have hR : R ≤ G.deleteEdges ({s(x, y)} : Set (Sym2 V)) := by
    intro u v h
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨(SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).1,
       (SimpleGraph.deleteEdges_adj.mp h).2⟩
  refine ⟨φ.restrictWithoutLast hR ?_⟩
  intro u v h heq
  apply (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).2
  exact SimpleGraph.Subgraph.mem_edgeSet.mpr (show J.Adj u v from ⟨hR h, heq⟩)

/-- 剥掉真实删根色表中指定的一类匹配后，极小不可色核仍含原来的真根。 -/
theorem exists_rooted_obstruction_shave_colour [Finite V] {x y : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) (k + 1))
    (hG : ¬ HasKColouring G (k + 1)) (c : Fin (k + 1)) :
    let J := φ.colourMatching c (G.deleteEdges_le _)
    ∃ F ≤ G.deleteEdges J.edgeSet, EdgeMinimalObstruction F k ∧ F.Adj x y := by
  let ψ := φ.relabelColouring (Equiv.swap c (Fin.last k))
  let J := φ.colourMatching c (G.deleteEdges_le _)
  let J' := ψ.colourMatching (Fin.last k) (G.deleteEdges_le _)
  have hj : J.edgeSet = J'.edgeSet := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      change (∃ h, φ.colour h = c) ↔
        (∃ h, (Equiv.swap c (Fin.last k)) (φ.colour h) = Fin.last k)
      constructor
      · rintro ⟨e, he⟩
        exact ⟨e, he ▸ Equiv.swap_apply_left c (Fin.last k)⟩
      · rintro ⟨e, he⟩
        exact ⟨e, (Equiv.swap c (Fin.last k)).injective
          (he.trans (Equiv.swap_apply_left c (Fin.last k)).symm)⟩
  have hres : ¬ HasKColouring (G.deleteEdges J.edgeSet) k := by
    rintro ⟨ρ⟩
    exact hG ⟨ρ.restoreMatching (φ.colourMatching_isMatching c (G.deleteEdges_le _))⟩
  have hroot : HasKColouring
      ((G.deleteEdges J.edgeSet).deleteEdges ({s(x, y)} : Set (Sym2 V))) k := by
    rw [hj]
    exact residual_root_colourable ψ
  exact exists_rooted_edgeMinimalObstruction hres hroot

end Main7
