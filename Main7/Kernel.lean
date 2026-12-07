import Main7.EdgeColoring
import Mathlib.Order.Preorder.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Main7

variable {V : Type*} {k : ℕ} {F G : SimpleGraph V}

/-- 沿真实边包含关系限制原色表。顶点类型保持不变。 -/
def ProperEdgeColouring.restrict (φ : ProperEdgeColouring G k) (hFG : F ≤ G) :
    ProperEdgeColouring F k where
  colour := fun {_a _b} h ↦ φ.colour (hFG h)
  symmetric := fun {_a _b} h ↦ φ.symmetric (hFG h)
  proper := fun {_a _b _c} h₁ h₂ hne ↦ φ.proper (hFG h₁) (hFG h₂) hne

theorem HasKColouring.mono (h : HasKColouring G k) (hFG : F ≤ G) : HasKColouring F k :=
  h.elim fun φ ↦ ⟨φ.restrict hFG⟩

/-- 真实边极小不可色核。用原顶点载体表示，允许存在孤立点。 -/
structure EdgeMinimalObstruction (F : SimpleGraph V) (k : ℕ) : Prop where
  uncolourable : ¬ HasKColouring F k
  proper_colourable : ∀ J < F, HasKColouring J k

/-- 有限不可色图含实际边极小不可色子图。 -/
theorem exists_edgeMinimalObstruction [Finite V] (hG : ¬ HasKColouring G k) :
    ∃ F ≤ G, EdgeMinimalObstruction F k := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let candidates : Set (SimpleGraph V) := {F | F ≤ G ∧ ¬ HasKColouring F k}
  obtain ⟨F, hF⟩ := candidates.toFinite.exists_minimal ⟨G, le_rfl, hG⟩
  have hf : F ≤ G ∧ ¬ HasKColouring F k := hF.prop
  refine ⟨F, hf.1, hf.2, ?_⟩
  intro J hJF
  by_contra hc
  exact hF.not_prop_of_lt hJF ⟨hJF.le.trans hf.1, hc⟩

theorem EdgeMinimalObstruction.colour_delete_edge (hF : EdgeMinimalObstruction F k)
    {v w : V} (hw : F.Adj v w) :
    HasKColouring (F.deleteEdges ({s(v, w)} : Set (Sym2 V))) k := by
  have hle := F.deleteEdges_le ({s(v, w)} : Set (Sym2 V))
  refine hF.proper_colourable _ (lt_of_le_of_ne hle ?_)
  intro heq
  have hdel : (F.deleteEdges ({s(v, w)} : Set (Sym2 V))).Adj v w := heq.symm ▸ hw
  exact (SimpleGraph.deleteEdges_adj.mp hdel).2 (Set.mem_singleton _)

/-- 若删根后的宿主可色，则每个不可色子图都保留这条物理根边。 -/
theorem retains_root_of_uncolourable (hFG : F ≤ G) (hF : ¬ HasKColouring F k)
    {v w : V} (hdel : HasKColouring (G.deleteEdges ({s(v, w)} : Set (Sym2 V))) k) :
    F.Adj v w := by
  by_contra hroot
  apply hF
  refine hdel.mono ?_
  intro a b hab
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hFG hab, ?_⟩
  intro hmem
  have heq : s(a, b) = s(v, w) := Set.mem_singleton_iff.mp hmem
  rcases (Sym2.mk_eq_mk_iff (p := (a, b)) (q := (v, w))).mp heq with h | h
  · have h₁ : a = v := congrArg Prod.fst h
    have h₂ : b = w := congrArg Prod.snd h
    exact hroot (by simpa [h₁, h₂] using hab)
  · have h₁ : a = w := congrArg Prod.fst h
    have h₂ : b = v := congrArg Prod.snd h
    exact hroot (by simpa [h₁, h₂] using hab.symm)

theorem exists_rooted_edgeMinimalObstruction [Finite V] (hG : ¬ HasKColouring G k)
    {v w : V} (hdel : HasKColouring (G.deleteEdges ({s(v, w)} : Set (Sym2 V))) k) :
    ∃ F ≤ G, EdgeMinimalObstruction F k ∧ F.Adj v w := by
  obtain ⟨F, hFG, hF⟩ := exists_edgeMinimalObstruction hG
  exact ⟨F, hFG, hF, retains_root_of_uncolourable hFG hF.uncolourable hdel⟩


/-- 真极小不可色核的全部实际边在同一连通分量。 -/
theorem EdgeMinimalObstruction.reachable_of_edges (hF : EdgeMinimalObstruction F k)
    {a b c d : V} (hab : F.Adj a b) (hcd : F.Adj c d) : F.Reachable a c := by
  classical
  let side : V → Prop := F.Reachable a
  have sameSide {u v : V} (h : F.Adj u v) : side u ↔ side v :=
    ⟨fun hu ↦ hu.trans h.reachable, fun hv ↦ hv.trans h.symm.reachable⟩
  let sideGraph (p : V → Prop) : SimpleGraph V :=
    { Adj := fun u v ↦ F.Adj u v ∧ p u ∧ p v
      symm := ⟨fun _ _ ⟨h, hu, hv⟩ ↦ ⟨h.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨h, _, _⟩ ↦ h.ne rfl⟩ }
  by_contra hreach
  have hca : ¬ side c := hreach
  have haa : side a := SimpleGraph.Reachable.rfl
  have leftStrict : sideGraph side < F := by
    refine lt_of_le_not_ge (fun _ _ h ↦ h.1) ?_
    intro h
    exact hca (h hcd).2.1
  have rightStrict : sideGraph (fun t ↦ ¬ side t) < F := by
    refine lt_of_le_not_ge (fun _ _ h ↦ h.1) ?_
    intro h
    exact (h hab).2.1 haa
  obtain ⟨φ⟩ := hF.proper_colourable _ leftStrict
  obtain ⟨ψ⟩ := hF.proper_colourable _ rightStrict
  apply hF.uncolourable
  let col : EdgeColour F k := fun {u v} (h : F.Adj u v) ↦
    if hu : side u then φ.colour ⟨h, hu, (sameSide h).mp hu⟩
    else ψ.colour ⟨h, hu, fun hv ↦ hu ((sameSide h).mpr hv)⟩
  refine ⟨{ colour := col, symmetric := ?_, proper := ?_ }⟩
  · intro u v huv
    by_cases hu : side u
    · have hv := (sameSide huv).mp hu
      simpa [col, hu, hv] using φ.symmetric (show (sideGraph side).Adj u v
        from ⟨huv, hu, hv⟩)
    · have hv : ¬ side v := fun hv ↦ hu ((sameSide huv).mpr hv)
      simpa [col, hu, hv] using ψ.symmetric
        (show (sideGraph (fun t ↦ ¬ side t)).Adj u v from ⟨huv, hu, hv⟩)
  · intro u v w huv huw hn
    by_cases hu : side u
    · have hv := (sameSide huv).mp hu
      have hw := (sameSide huw).mp hu
      simpa [col, hu] using φ.proper
        (show (sideGraph side).Adj u v from ⟨huv, hu, hv⟩)
        (show (sideGraph side).Adj u w from ⟨huw, hu, hw⟩) hn
    · have hv : ¬ side v := fun hv ↦ hu ((sameSide huv).mpr hv)
      have hw : ¬ side w := fun hw ↦ hu ((sameSide huw).mpr hw)
      simpa [col, hu] using ψ.proper
        (show (sideGraph (fun t ↦ ¬ side t)).Adj u v from ⟨huv, hu, hv⟩)
        (show (sideGraph (fun t ↦ ¬ side t)).Adj u w from ⟨huw, hu, hw⟩) hn


end Main7




