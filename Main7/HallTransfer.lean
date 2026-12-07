import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Matching

open Finset

namespace Main7

variable {V : Type*} {G : SimpleGraph V}

section HallCount

variable [DecidableEq V] [DecidableRel G.Adj]

/-- 原图中实际接触左岸点集的右岸顶点。 -/
def hallNeighbourhood (G : SimpleGraph V) [DecidableRel G.Adj] (X Q : Finset V) : Finset V :=
  X.biUnion (fun a ↦ Q.bipartiteAbove G.Adj a)

theorem mem_hallNeighbourhood {X Q : Finset V} {v : V} :
    v ∈ hallNeighbourhood G X Q ↔ v ∈ Q ∧ ∃ a ∈ X, G.Adj a v := by
  simp only [hallNeighbourhood, Finset.mem_biUnion, Finset.mem_bipartiteAbove]
  constructor
  · rintro ⟨a, ha, hv, hadj⟩
    exact ⟨hv, a, ha, hadj⟩
  · rintro ⟨hv, a, ha, hadj⟩
    exact ⟨a, ha, hv, hadj⟩

theorem bipartiteAbove_subset_hallNeighbourhood {X Q : Finset V} {a : V} (ha : a ∈ X) :
    Q.bipartiteAbove G.Adj a ⊆ hallNeighbourhood G X Q := by
  intro q hq
  obtain ⟨hqQ, hAdj⟩ := (Finset.mem_bipartiteAbove G.Adj).mp hq
  exact mem_hallNeighbourhood.mpr ⟨hqQ, a, ha, hAdj⟩

/-- 排除四行共用五个实际邻点后，四行的并邻集至少有六个点。 -/
theorem d5_four_support_of_no_common_five {A Q : Finset V}
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hNo : ∀ X ⊆ A, ∀ Y ⊆ Q, X.card = 4 → Y.card = 5 →
      ¬ (∀ a ∈ X, ∀ q ∈ Y, G.Adj a q)) :
    ∀ X ⊆ A, X.card = 4 → 6 ≤ (hallNeighbourhood G X Q).card := by
  intro X hX h4
  let N := hallNeighbourhood G X Q
  change 6 ≤ N.card
  by_contra h6
  have hN : N ⊆ Q := fun _ hq ↦ (mem_hallNeighbourhood.mp hq).1
  have hNE : X.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hNE
  have hCardGe : 5 ≤ N.card := (hA a (hX ha)).trans
    (Finset.card_le_card (bipartiteAbove_subset_hallNeighbourhood (Q := Q) ha))
  have h5 : N.card = 5 := by omega
  apply hNo X hX N hN h4 h5
  intro v hv q hq
  have heq : Q.bipartiteAbove G.Adj v = N :=
    Finset.eq_of_subset_of_card_le (bipartiteAbove_subset_hallNeighbourhood hv)
      (h5.symm ▸ hA v (hX hv))
  exact ((Finset.mem_bipartiteAbove G.Adj).mp (heq.symm ▸ hq)).2

/-- 左岸每点至少五邻、右岸负载至多四，且四点的邻集至少六点时，每个非空左子集有两点余量。 -/
theorem d5_hall_neighbourhood_slack {A Q X : Finset V}
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hQ : ∀ q ∈ Q, (A.bipartiteBelow G.Adj q).card ≤ 4)
    (hFour : ∀ S ⊆ A, S.card = 4 → 6 ≤ (hallNeighbourhood G S Q).card)
    (hX : X ⊆ A) (hne : X.Nonempty) :
    X.card + 2 ≤ (hallNeighbourhood G X Q).card := by
  let N := hallNeighbourhood G X Q
  have hrow (a : V) (ha : a ∈ X) : Q.bipartiteAbove G.Adj a = N.bipartiteAbove G.Adj a := by
    ext q
    simp only [Finset.mem_bipartiteAbove, N, mem_hallNeighbourhood]
    exact ⟨fun ⟨hq, he⟩ ↦ ⟨⟨hq, a, ha, he⟩, he⟩, fun ⟨⟨hq, _⟩, he⟩ ↦ ⟨hq, he⟩⟩
  have hsmall : 5 ≤ N.card := by
    obtain ⟨a, ha⟩ := hne
    exact (hA a (hX ha)).trans
      (Finset.card_le_card (bipartiteAbove_subset_hallNeighbourhood ha))
  have hb : X.card * 5 ≤ N.card * 4 := by
    apply Finset.card_mul_le_card_mul G.Adj
    · intro a ha
      rw [← hrow a ha]
      exact hA a (hX ha)
    · intro q hq
      apply le_trans _ (hQ q (mem_hallNeighbourhood.mp hq).1)
      apply Finset.card_le_card
      intro a ha
      obtain ⟨hax, haq⟩ := (Finset.mem_bipartiteBelow G.Adj).mp ha
      exact (Finset.mem_bipartiteBelow G.Adj).mpr ⟨hX hax, haq⟩
  change X.card + 2 ≤ N.card
  by_cases he : X.card = 4
  · simpa only [he] using hFour X hX he
  · omega

/-- 删至多两个右岸顶点后，原图剩余邻集满足 Hall 条件。 -/
theorem d5_hall_after_removing {A Q R X : Finset V}
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hQ : ∀ q ∈ Q, (A.bipartiteBelow G.Adj q).card ≤ 4)
    (hFour : ∀ S ⊆ A, S.card = 4 → 6 ≤ (hallNeighbourhood G S Q).card)
    (hR : R.card ≤ 2) (hX : X ⊆ A) :
    X.card ≤ (hallNeighbourhood G X (Q \ R)).card := by
  by_cases he : X = ∅
  · subst X
    simp
  · have hbound := d5_hall_neighbourhood_slack hA hQ hFour hX
      (Finset.nonempty_iff_ne_empty.mpr he)
    have hdiff : hallNeighbourhood G X (Q \ R) = hallNeighbourhood G X Q \ R := by
      ext v
      simp only [mem_hallNeighbourhood, Finset.mem_sdiff]
      tauto
    rw [hdiff]
    have hcard : (hallNeighbourhood G X Q).card ≤ (hallNeighbourhood G X Q \ R).card + R.card :=
      Finset.card_le_card_sdiff_add_card
    omega

/-- 删至多两个右岸顶点后，可单射选择其余实际右岸邻点。 -/
theorem d5_exists_injective_neighbour_choice {A Q R : Finset V}
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hQ : ∀ q ∈ Q, (A.bipartiteBelow G.Adj q).card ≤ 4)
    (hFour : ∀ S ⊆ A, S.card = 4 → 6 ≤ (hallNeighbourhood G S Q).card)
    (hR : R.card ≤ 2) :
    ∃ f : ↥A → V, Function.Injective f ∧ ∀ a : ↥A, f a ∈ Q \ R ∧ G.Adj a (f a) := by
  let lists (a : ↥A) := (Q \ R).bipartiteAbove G.Adj (a : V)
  have hh (s : Finset ↥A) : s.card ≤ (s.biUnion lists).card := by
    let X := s.image (fun a : ↥A ↦ (a : V))
    have hX : X ⊆ A := by
      intro a ha
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
      exact a'.property
    have h := d5_hall_after_removing hA hQ hFour hR hX
    simpa only [X, Finset.card_image_of_injective _ Subtype.val_injective,
      hallNeighbourhood, Finset.image_biUnion, lists] using h
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' lists).mp hh
  exact ⟨f, hf, fun a ↦ (Finset.mem_bipartiteAbove G.Adj).mp (hm a)⟩

end HallCount

section PhysicalMatching

variable {A : Finset V}

/-- 将相互分离的端点选择落实为原图单边子图的并。 -/
noncomputable def choiceMatching (f : ↥A → V) (hAdj : ∀ a : ↥A, G.Adj a (f a)) : G.Subgraph :=
  ⨆ a : ↥A, G.subgraphOfAdj (hAdj a)

theorem choiceMatching_verts (f : ↥A → V) (hAdj : ∀ a : ↥A, G.Adj a (f a)) :
    (choiceMatching f hAdj).verts = (↑A : Set V) ∪ Set.range f := by
  ext v
  simp only [choiceMatching, SimpleGraph.Subgraph.verts_iSup, Set.mem_iUnion,
    SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
    Finset.mem_coe, Set.mem_range]
  constructor
  · rintro ⟨a, hv | hv⟩
    · exact .inl (hv.symm ▸ a.property)
    · exact .inr ⟨a, hv.symm⟩
  · rintro (hv | ⟨a, hv⟩)
    · exact ⟨⟨v, hv⟩, .inl rfl⟩
    · exact ⟨a, .inr hv.symm⟩

theorem choiceMatching_edgeSet (f : ↥A → V) (hAdj : ∀ a : ↥A, G.Adj a (f a)) :
    (choiceMatching f hAdj).edgeSet = Set.range (fun a : ↥A ↦ s((a : V), f a)) := by
  ext edge
  simp only [choiceMatching, SimpleGraph.Subgraph.edgeSet_iSup, SimpleGraph.edgeSet_subgraphOfAdj,
    Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, eq_comm]

theorem choiceMatching_adj_iff (f : ↥A → V) (hAdj : ∀ a : ↥A, G.Adj a (f a)) {u v : V} :
    (choiceMatching f hAdj).Adj u v ↔
      ∃ a : ↥A, ((a : V) = u ∧ f a = v) ∨ ((a : V) = v ∧ f a = u) := by
  rw [← SimpleGraph.Subgraph.mem_edgeSet, choiceMatching_edgeSet]
  simp only [Set.mem_range]
  constructor
  · rintro ⟨a, ha⟩
    use a
    rcases (Sym2.mk_eq_mk_iff (p := ((a : V), f a)) (q := (u, v))).mp ha with h | h
    · exact .inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact .inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨a, ha | ha⟩
    · exact ⟨a, (Sym2.mk_eq_mk_iff (p := ((a : V), f a)) (q := (u, v))).mpr
        (.inl (Prod.ext ha.1 ha.2))⟩
    · exact ⟨a, (Sym2.mk_eq_mk_iff (p := ((a : V), f a)) (q := (u, v))).mpr
        (.inr (Prod.ext ha.1 ha.2))⟩

/-- 单射的右岸代表均在左岸外时，得到一个实际原图匹配。 -/
theorem choiceMatching_isMatching (f : ↥A → V) (hAdj : ∀ a : ↥A, G.Adj a (f a))
    (hInj : Function.Injective f) (hAway : ∀ a, f a ∉ A) :
    (choiceMatching f hAdj).IsMatching := by
  apply SimpleGraph.Subgraph.IsMatching.iSup
  · exact fun a ↦ SimpleGraph.Subgraph.IsMatching.subgraphOfAdj (hAdj a)
  · intro a b hab
    simp only [SimpleGraph.support_subgraphOfAdj]
    apply Set.disjoint_left.mpr
    intro v ha hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hab (Subtype.ext (ha.symm.trans hb))
    · exact hAway b ((ha.symm.trans hb) ▸ a.property)
    · exact hAway a ((hb.symm.trans ha) ▸ b.property)
    · exact hab (hInj (ha.symm.trans hb))

variable [DecidableEq V] [DecidableRel G.Adj]

/-- 删去至多两个指定右岸点，存在覆盖左岸的实际跨岸匹配。 -/
theorem d5_exists_matching_avoiding {Q R : Finset V}
    (hDis : Disjoint A Q)
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hQ : ∀ q ∈ Q, (A.bipartiteBelow G.Adj q).card ≤ 4)
    (hFour : ∀ S ⊆ A, S.card = 4 → 6 ≤ (hallNeighbourhood G S Q).card)
    (hR : R.card ≤ 2) :
    ∃ J : G.Subgraph, J.IsMatching ∧ (↑A : Set V) ⊆ J.verts ∧
      ∀ ⦃u v : V⦄, J.Adj u v →
        (u ∈ A ∧ v ∈ Q \ R) ∨ (v ∈ A ∧ u ∈ Q \ R) := by
  obtain ⟨f, hf, hAdj⟩ := d5_exists_injective_neighbour_choice hA hQ hFour hR
  let J := choiceMatching f (fun a ↦ (hAdj a).2)
  have hAway (a : ↥A) : f a ∉ A :=
    fun h ↦ Finset.disjoint_left.mp hDis h (Finset.mem_sdiff.mp (hAdj a).1).1
  refine ⟨J, choiceMatching_isMatching f _ hf hAway, ?_, ?_⟩
  · simp only [J, choiceMatching_verts]
    exact Set.subset_union_left
  · intro u v huv
    obtain ⟨a, ha | ha⟩ := (choiceMatching_adj_iff f _).mp huv
    · exact .inl ⟨ha.1 ▸ a.property, ha.2 ▸ (hAdj a).1⟩
    · exact .inr ⟨ha.1 ▸ a.property, ha.2 ▸ (hAdj a).1⟩

omit [DecidableRel G.Adj] in
private theorem range_eq_finset_of_card {T : Finset V} (f : ↥A → V)
    (hInj : Function.Injective f) (hMem : ∀ a, f a ∈ T) (hCard : T.card = A.card) :
    Set.range f = (↑T : Set V) := by
  let U := A.attach.image f
  have hSub : U ⊆ T := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact hMem a
  have hU : U.card = A.card := by simp [U, Finset.card_image_of_injective _ hInj]
  have he : U = T := Finset.eq_of_subset_of_card_le hSub (hCard.trans hU.symm).le
  rw [← he]
  ext v
  simp [U, eq_comm]

/-- 左右规模差二时，补上指定右岸真边得到原图完美匹配，且它是唯一右岸内匹配边。 -/
theorem d5_exists_perfect_matching_with_edge [Fintype V] {Q : Finset V} {x y : V}
    (hDis : Disjoint A Q) (hCover : A ∪ Q = univ) (hSize : Q.card = A.card + 2)
    (hx : x ∈ Q) (hy : y ∈ Q) (hxy : G.Adj x y)
    (hA : ∀ a ∈ A, 5 ≤ (Q.bipartiteAbove G.Adj a).card)
    (hQ : ∀ q ∈ Q, (A.bipartiteBelow G.Adj q).card ≤ 4)
    (hFour : ∀ S ⊆ A, S.card = 4 → 6 ≤ (hallNeighbourhood G S Q).card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ M.Adj x y ∧
      ∀ ⦃u v : V⦄, u ∈ Q → v ∈ Q → (M.Adj u v ↔ s(u, v) = s(x, y)) := by
  let R : Finset V := {x, y}
  have hR : R.card = 2 := by simp [R, hxy.ne]
  have hRQ : R ⊆ Q := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | he
    · exact he.symm ▸ hx
    · exact (Finset.mem_singleton.mp he).symm ▸ hy
  have hCard : (Q \ R).card = A.card := by
    have h := Finset.card_sdiff_add_card_eq_card hRQ
    omega
  obtain ⟨f, hf, hAdj⟩ := d5_exists_injective_neighbour_choice hA hQ hFour hR.le
  let J := choiceMatching f (fun a ↦ (hAdj a).2)
  let F := G.subgraphOfAdj hxy
  have hAway (a : ↥A) : f a ∉ A :=
    fun h ↦ Finset.disjoint_left.mp hDis h (Finset.mem_sdiff.mp (hAdj a).1).1
  have hJ : J.IsMatching := choiceMatching_isMatching f _ hf hAway
  have hF : F.IsMatching := SimpleGraph.Subgraph.IsMatching.subgraphOfAdj hxy
  have hVerts : J.verts = (↑A : Set V) ∪ ↑(Q \ R) := by
    simp only [J, choiceMatching_verts, range_eq_finset_of_card f hf (fun a ↦ (hAdj a).1) hCard]
  have hSupport : Disjoint J.support F.support := by
    rw [hJ.support_eq_verts, hVerts]
    simp only [F, SimpleGraph.support_subgraphOfAdj]
    apply Set.disjoint_left.mpr
    intro v hv hpair
    have hvR : v ∈ R := by simpa [R] using hpair
    rcases hv with hvA | hvQ
    · exact Finset.disjoint_left.mp hDis hvA (hRQ hvR)
    · exact (Finset.mem_sdiff.mp hvQ).2 hvR
  refine ⟨J ⊔ F, ⟨hJ.sup hF hSupport, ?_⟩, ?_, ?_⟩
  · rw [SimpleGraph.Subgraph.isSpanning_iff, SimpleGraph.Subgraph.verts_sup, hVerts]
    apply Set.eq_univ_of_forall
    intro v
    have hv : v ∈ A ∪ Q := by rw [hCover]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hv with hvA | hvQ
    · exact .inl (.inl hvA)
    · by_cases hvR : v ∈ R
      · exact .inr (by simpa [F, R, SimpleGraph.subgraphOfAdj_verts] using hvR)
      · exact .inl (.inr (Finset.mem_sdiff.mpr ⟨hvQ, hvR⟩))
  · exact SimpleGraph.Subgraph.sup_adj.mpr (.inr (SimpleGraph.subgraphOfAdj_adj_self hxy))
  · intro u v hu hv
    have hout : ¬ J.Adj u v := by
      intro h
      obtain ⟨a, ⟨he, _⟩ | ⟨he, _⟩⟩ := (choiceMatching_adj_iff f _).mp h
      · exact Finset.disjoint_left.mp hDis (he ▸ a.property) hu
      · exact Finset.disjoint_left.mp hDis (he ▸ a.property) hv
    rw [SimpleGraph.Subgraph.sup_adj]
    simp only [hout, false_or]
    change (G.subgraphOfAdj hxy).Adj u v ↔ _
    rw [← SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.edgeSet_subgraphOfAdj,
      Set.mem_singleton_iff]

end PhysicalMatching

/-- 当匹配在指定顶点集内恰有一条边时，诱导残图恰删去这条边。 -/
theorem induce_deleteMatching_eq_deleteEdge {J : G.Subgraph} {Q : Set V} {x y : V}
    (hx : x ∈ Q) (hy : y ∈ Q)
    (hOnly : ∀ ⦃u v : V⦄, u ∈ Q → v ∈ Q → (J.Adj u v ↔ s(u, v) = s(x, y))) :
    (G.deleteEdges J.edgeSet).induce Q =
      (G.induce Q).deleteEdges ({s((⟨x, hx⟩ : Q), (⟨y, hy⟩ : Q))} : Set (Sym2 Q)) := by
  ext u v
  have hPair : s((u : V), (v : V)) = s(x, y) ↔
      s(u, v) = s((⟨x, hx⟩ : Q), (⟨y, hy⟩ : Q)) := by
    change Sym2.map Subtype.val s(u, v) = Sym2.map Subtype.val s((⟨x, hx⟩ : Q), (⟨y, hy⟩ : Q)) ↔ _
    exact (Sym2.map.injective Subtype.val_injective).eq_iff
  simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, SimpleGraph.Subgraph.mem_edgeSet,
    hOnly u.property v.property, Set.mem_singleton_iff, hPair]

end Main7

