import Main7.ColourClass
import Main7.RootedRetention
import Mathlib.Data.Fintype.EquivFin

open Finset
open Classical

namespace Main7

variable {V : Type*} {G P : SimpleGraph V} {r k : ℕ} {x y : V}

/-- 通过单射将同一张真边色表换到另一套色名。 -/
def ProperEdgeColouring.embedColours (φ : ProperEdgeColouring G k) (ι : Fin k ↪ Fin r) :
    ProperEdgeColouring G r where
  colour := fun {_ _} e ↦ ι (φ.colour e)
  symmetric := fun e ↦ congrArg ι (φ.symmetric e)
  proper := fun e f hne h ↦ φ.proper e f hne (ι.injective h)

/-- 保留真边图自身可用原色盘的大小着色。 -/
noncomputable def ProperEdgeColouring.colouringOfRetainedGraph
    (φ : ProperEdgeColouring P r) (K : Finset (Fin r)) :
    ProperEdgeColouring (φ.retainedGraph K) K.card := by
  classical
  let enc : (↥K) ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let name {v w : V} (h : (φ.retainedGraph K).Adj v w) : ↥K :=
    ⟨φ.colour h.choose, h.choose_spec⟩
  refine { colour := fun {_ _} e ↦ enc (name e), symmetric := ?_, proper := ?_ }
  · intro v w e
    congr 1
    apply Subtype.ext
    exact φ.symmetric e.choose
  · intro v w z e f hne eq
    exact φ.proper e.choose f.choose hne (congrArg Subtype.val (enc.injective eq))

/-- 还原根后再删同一条原边，得到的正好是真保留图。 -/
theorem ProperEdgeColouring.rootedRetention_delete_root
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (K : Finset (Fin r)) :
    (φ.rootedRetention K).deleteEdges ({s(x, y)} : Set (Sym2 V)) = φ.retainedGraph K := by
  ext v w
  constructor
  · intro h
    obtain ⟨he, hnot⟩ := SimpleGraph.deleteEdges_adj.mp h
    change (φ.retainedGraph K).Adj v w ∨ (SimpleGraph.edge x y).Adj v w at he
    refine he.resolve_right ?_
    intro hedge
    apply hnot
    rw [SimpleGraph.edge_adj] at hedge
    rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Set.mem_singleton _
    · rw [Sym2.eq_swap]
      exact Set.mem_singleton _
  · intro h
    exact SimpleGraph.deleteEdges_adj.mpr
      ⟨Or.inl h, (SimpleGraph.deleteEdges_adj.mp (φ.retainedGraph_le K h)).2⟩

/-- 任意一次保留色盘手术都保留不可色性，剩余颜色保持原边原色。 -/
theorem ProperEdgeColouring.rootedRetention_uncolourable
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hG : ¬ HasKColouring G r) (K : Finset (Fin r)) :
    ¬ HasKColouring (φ.rootedRetention K) K.card := by
  classical
  rintro ⟨ψ⟩
  let enc : (↥K) ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
  let incl : Fin K.card ↪ Fin r :=
    { toFun := fun i ↦ (enc.symm i).val
      inj' := fun i j h ↦ enc.symm.injective (Subtype.ext h) }
  let frozen := φ.retainedGraph (univ \ K)
  let frozenTable := φ.restrict (φ.retainedGraph_le (univ \ K))
  have cover {v w : V} (h : G.Adj v w) : (φ.rootedRetention K).Adj v w ∨ frozen.Adj v w := by
    by_cases he : s(v, w) ∈ ({s(x, y)} : Set (Sym2 V))
    · left
      change (φ.retainedGraph K).Adj v w ∨ (SimpleGraph.edge x y).Adj v w
      right
      rw [SimpleGraph.edge_adj]
      rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (x, y))).mp
        (Set.mem_singleton_iff.mp he) with hp | hp
      · exact ⟨Or.inl ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, h.ne⟩
      · exact ⟨Or.inr ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩, h.ne⟩
    · let e := SimpleGraph.deleteEdges_adj.mpr ⟨h, he⟩
      by_cases hc : φ.colour e ∈ K
      · exact Or.inl (Or.inl ⟨e, hc⟩)
      · exact Or.inr ⟨e, Finset.mem_sdiff.mpr ⟨mem_univ _, hc⟩⟩
  apply hG
  apply hasKColouring_of_complementary_palettes (fun c ↦ c ∈ K) cover
      (ψ.embedColours incl) frozenTable
  · intro v w h
    exact (enc.symm (ψ.colour h)).property
  · intro v w h
    exact (Finset.mem_sdiff.mp h.choose_spec).2

/-- 任意保留色盘的实际边极小核，同时保留根、宿主度界和原根删边色表。 -/
theorem exists_rooted_obstruction_keep_palette [Fintype V]
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r)
    (hG : ¬ HasKColouring G r) (hxy : G.Adj x y) (K : Finset (Fin r))
    (hx : (φ.retainedMissing K x).Nonempty) (hy : (φ.retainedMissing K y).Nonempty) :
    let H := φ.rootedRetention K
    (∀ v, H.degree v ≤ K.card) ∧
    ∃ F ≤ H, EdgeMinimalObstruction F K.card ∧ F.Adj x y := by
  have hdel : HasKColouring ((φ.rootedRetention K).deleteEdges ({s(x, y)} : Set (Sym2 V)))
      K.card := by
    rw [φ.rootedRetention_delete_root K]
    exact ⟨φ.colouringOfRetainedGraph K⟩
  exact ⟨(φ.rootedRetention_degree_bound_iff K hxy).mpr ⟨hx, hy⟩,
    exists_rooted_edgeMinimalObstruction (φ.rootedRetention_uncolourable hG K) hdel⟩

end Main7

