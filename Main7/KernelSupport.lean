import Main7.MatchingDescent
import Main7.Critical

namespace Main7

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- 将实际色表限制到指定顶点诱导图。 -/
def ProperEdgeColouring.induce (φ : ProperEdgeColouring G k) (S : Set V) :
    ProperEdgeColouring (G.induce S) k where
  colour := fun {_ _} e ↦ φ.colour (SimpleGraph.induce_adj.mp e)
  symmetric := fun e ↦ φ.symmetric (SimpleGraph.induce_adj.mp e)
  proper := fun e f hne ↦ φ.proper (SimpleGraph.induce_adj.mp e) (SimpleGraph.induce_adj.mp f)
    (fun h ↦ hne (Subtype.ext h))

/-- 若指定点集包含所有非孤立点，则其诱导色表逐条覆盖全部真实原边。 -/
def ProperEdgeColouring.ofInduce {S : Set V} (φ : ProperEdgeColouring (G.induce S) k)
    (hS : G.support ⊆ S) : ProperEdgeColouring G k where
  colour := fun {v w} e ↦
    φ.colour (v := ⟨v, hS e.left_mem_support⟩) (w := ⟨w, hS e.right_mem_support⟩) e
  symmetric := fun {v w} e ↦
    φ.symmetric (v := ⟨v, hS e.left_mem_support⟩) (w := ⟨w, hS e.right_mem_support⟩) e
  proper := fun {v w z} e f hne ↦
    φ.proper (v := ⟨v, hS e.left_mem_support⟩) (w := ⟨w, hS e.right_mem_support⟩)
      (x := ⟨z, hS f.right_mem_support⟩) e f (fun h ↦ hne (congrArg Subtype.val h))

theorem HasKColouring.induce (h : HasKColouring G k) (S : Set V) :
    HasKColouring (G.induce S) k :=
  h.elim (fun φ ↦ ⟨φ.induce S⟩)

/-- 添删孤立点保持可用指定色盘着色。 -/
theorem hasKColouring_induce_iff_of_support_subset {S : Set V} (hS : G.support ⊆ S) :
    HasKColouring (G.induce S) k ↔ HasKColouring G k :=
  ⟨fun h ↦ h.elim (fun φ ↦ ⟨φ.ofInduce hS⟩), fun h ↦ h.induce S⟩

private theorem hasKColouring_bot : HasKColouring (⊥ : SimpleGraph V) k :=
  ⟨{ colour := fun {_ _} e ↦ False.elim e
     symmetric := fun e ↦ False.elim e
     proper := fun e _ _ ↦ False.elim e }⟩

private theorem ne_bot_of_not_hasKColouring (hG : ¬ HasKColouring G k) : G ≠ ⊥ :=
  fun he ↦ hG (he.symm ▸ hasKColouring_bot)

/-- 真核能在多一种颜色时着色。将任一实际原边恢复为单边匹配。 -/
theorem EdgeMinimalObstruction.has_succ_colouring (hG : EdgeMinimalObstruction G k) :
    HasKColouring G (k + 1) := by
  obtain ⟨a, b, e⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
    (ne_bot_of_not_hasKColouring hG.uncolourable)
  let J := G.subgraphOfAdj e
  have hdel : HasKColouring (G.deleteEdges J.edgeSet) k := by
    simpa only [J, SimpleGraph.edgeSet_subgraphOfAdj] using hG.colour_delete_edge e
  obtain ⟨φ⟩ := hdel
  exact ⟨φ.restoreMatching (SimpleGraph.Subgraph.IsMatching.subgraphOfAdj e)⟩

/-- 诱导图可以去掉任意孤立点，同时保持真实边极小不可色性。 -/
theorem edgeMinimalObstruction_induce_iff_of_support_subset {S : Set V} (hS : G.support ⊆ S) :
    EdgeMinimalObstruction (G.induce S) k ↔ EdgeMinimalObstruction G k := by
  constructor
  · intro h
    refine ⟨fun hG ↦ h.uncolourable (hG.induce S), ?_⟩
    intro J hJ
    have hJS : J.support ⊆ S := fun _ ⟨w, e⟩ ↦ hS ((hJ.le e).left_mem_support)
    have hlt : J.induce S < G.induce S := by
      apply lt_of_le_of_ne ((SimpleGraph.comap_monotone _) hJ.le)
      intro he
      apply hJ.ne
      calc
        J = (J.induce S).spanningCoe := ((J.spanningCoe_induce_eq_self S).2 hJS).symm
        _ = (G.induce S).spanningCoe := congrArg SimpleGraph.spanningCoe he
        _ = G := (G.spanningCoe_induce_eq_self S).2 hS
    exact (hasKColouring_induce_iff_of_support_subset hJS).1 (h.proper_colourable _ hlt)
  · intro h
    refine ⟨fun hG ↦ h.uncolourable
      ((hasKColouring_induce_iff_of_support_subset hS).1 hG), ?_⟩
    intro J hJ
    have hg : (G.induce S).spanningCoe = G := (G.spanningCoe_induce_eq_self S).2 hS
    have hlt : J.spanningCoe < G := by
      rw [← hg]
      apply lt_of_le_of_ne ((SimpleGraph.map_monotone _) hJ.le)
      exact fun he ↦ hJ.ne ((SimpleGraph.map_injective (Function.Embedding.subtype _)) he)
    have hc := (h.proper_colourable _ hlt).induce S
    simpa only [SimpleGraph.induce_spanningCoe] using hc

/-- 在所有非孤立点上的诱导图仍为真实边极小不可色核。 -/
theorem EdgeMinimalObstruction.induce_support (hG : EdgeMinimalObstruction G k) :
    EdgeMinimalObstruction (G.induce G.support) k :=
  (edgeMinimalObstruction_induce_iff_of_support_subset Set.Subset.rfl).2 hG

/-- 真核的非孤立顶点恰为任一实际边端点所在的完整分量。 -/
theorem EdgeMinimalObstruction.component_supp_eq_support (hG : EdgeMinimalObstruction G k)
    {a b : V} (e : G.Adj a b) : (G.connectedComponentMk a).supp = G.support := by
  let C := G.connectedComponentMk a
  have ha : a ∈ C.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff C a).2 rfl
  ext v
  constructor
  · intro hv
    by_cases he : v = a
    · exact he.symm ▸ e.left_mem_support
    · exact SimpleGraph.mem_support_of_reachable he (C.reachable_of_mem_supp hv ha)
  · rintro ⟨w, ev⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff C v).2
      (SimpleGraph.ConnectedComponent.sound (hG.reachable_of_edges e ev).symm)

/-- 去掉所有孤立点后，真核具有标准图论意义下的连通性。 -/
theorem EdgeMinimalObstruction.induce_support_connected (hG : EdgeMinimalObstruction G k) :
    (G.induce G.support).Connected := by
  obtain ⟨a, b, e⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp
    (ne_bot_of_not_hasKColouring hG.uncolourable)
  rw [← hG.component_supp_eq_support e]
  exact (G.connectedComponentMk a).connected_toSimpleGraph

/-- 删除孤立点后，原图所有非孤立点仍然非孤立。 -/
theorem induce_support_support_eq_univ : (G.induce G.support).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨w, e⟩ := (G.mem_support).mp v.property
  exact ⟨⟨w, e.right_mem_support⟩, SimpleGraph.induce_adj.mpr e⟩

/-- 非孤立点诱导图的边逐条对应原物理边。 -/
theorem induce_support_edgeSet_image :
    (Function.Embedding.subtype (· ∈ G.support)).sym2Map ''
        (G.induce G.support).edgeSet = G.edgeSet := by
  rw [← SimpleGraph.edgeSet_map]
  change (G.induce G.support).spanningCoe.edgeSet = G.edgeSet
  rw [SimpleGraph.spanningCoe_induce_support]

/-- 非孤立点诱导图中的一个实际邻点，正是对应的原图邻点。 -/
def induce_support_neighborEquiv (v : G.support) :
    ((G.induce G.support).neighborSet v) ≃ G.neighborSet (v : V) where
  toFun w := ⟨((w : G.support) : V), SimpleGraph.induce_adj.mp w.property⟩
  invFun w := ⟨⟨(w : V), (G.neighborSet_subset_support v) w.property⟩,
    SimpleGraph.induce_adj.mpr w.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

/-- 非孤立顶点上的实际诱导图逐点保留原图度数。 -/
theorem induce_support_degree_eq (v : G.support)
    [Fintype ((G.induce G.support).neighborSet v)] [Fintype (G.neighborSet (v : V))] :
    (G.induce G.support).degree v = G.degree v := by
  simpa only [SimpleGraph.card_neighborSet_eq_degree] using
    Fintype.card_congr (induce_support_neighborEquiv v)

section Finite

variable [Fintype V] [Fintype G.support] [DecidableRel G.Adj]
variable [DecidableRel (G.induce G.support).Adj]

/-- 满足七度上界且取到七度的真实核，在去掉孤立点后满足七临界图接口。 -/
theorem EdgeMinimalObstruction.sevenCritical_induce_support (hG : EdgeMinimalObstruction G 7)
    (hcap : ∀ v, G.degree v ≤ 7) (hfull : ∃ v, G.degree v = 7) :
    SevenCritical (G.induce G.support) := by
  obtain ⟨v, hv⟩ := hfull
  have hs : v ∈ G.support := by
    rw [← SimpleGraph.degree_pos_iff_mem_support, hv]
    decide
  exact
    { connected := hG.induce_support_connected
      max_degree_le := fun u ↦ (induce_support_degree_eq u).trans_le (hcap u)
      has_degree_seven := ⟨⟨v, hs⟩, (induce_support_degree_eq _).trans hv⟩
      no_seven_colour := hG.induce_support.uncolourable
      edge_deletion_seven_colour := fun e ↦ hG.induce_support.colour_delete_edge e }

end Finite

end Main7

