import Main7.InducedPhysicalSlots
import Mathlib.Combinatorics.SimpleGraph.Tutte

open Finset
open Classical
open scoped BigOperators

namespace Main7

variable {V : Type*} [Fintype V]

/-- 真图删去一岸后的分块。各块间没有边，各块内部不要求连通。 -/
structure TuttePartition (G : SimpleGraph V) (Z : Finset V) (ι : Type*) [Fintype ι] where
  blocks : ι → Finset V
  disjoint : Pairwise (fun i j ↦ Disjoint (blocks i) (blocks j))
  cover : univ.biUnion blocks = univ \ Z
  noBetween : ∀ i j, i ≠ j → ∀ x ∈ blocks i, ∀ y ∈ blocks j, ¬ G.Adj x y

namespace TuttePartition

variable {ι : Type*} [Fintype ι] {G H : SimpleGraph V} {Z : Finset V}

/-- 删边不改变已有物理分块。 -/
def mono (P : TuttePartition G Z ι) (h : H ≤ G) : TuttePartition H Z ι where
  blocks := P.blocks
  disjoint := P.disjoint
  cover := P.cover
  noBetween := fun i j hij x hx y hy he ↦ P.noBetween i j hij x hx y hy (h he)

/-- 岸内无向边数，用整数表达缺额。 -/
noncomputable def insideEdges (G : SimpleGraph V) (C : Finset V) : ℤ :=
  ((G.induce (↑C : Set V)).edgeFinset.card : ℤ)

theorem twice_insideEdges (G : SimpleGraph V) (C : Finset V) :
    2 * insideEdges G C = edgesBetween G C C :=
  (sum_neighboursIn_eq_two_induced_edges G C).symm

theorem edgeFinset_card_eq_natCard (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = Nat.card G.edgeSet := by
  rw [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]

theorem twice_edgeCount (G : SimpleGraph V) :
    2 * (G.edgeFinset.card : ℤ) = edgesBetween G univ univ := by
  unfold edgesBetween
  simp only [neighboursIn_univ, ← Nat.cast_sum]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges.symm

private theorem edgesBetween_complement_eq (P : TuttePartition G Z ι) :
    edgesBetween G (univ \ Z) (univ \ Z) =
      ∑ i, edgesBetween G (P.blocks i) (P.blocks i) := by
  have hpart (i : ι) (v : V) (hv : v ∈ P.blocks i) :
      neighboursIn G (univ \ Z) v = neighboursIn G (P.blocks i) v := by
    rw [← P.cover]
    unfold neighboursIn
    rw [Finset.sum_biUnion (fun x _ y _ hxy ↦ P.disjoint hxy)]
    apply Finset.sum_eq_single i
    · intro j _ hji
      apply Finset.sum_eq_zero
      intro w hw
      simp [P.noBetween i j hji.symm v hv w hw]
    · simp
  unfold edgesBetween
  rw (occs := .pos [1]) [← P.cover]
  rw [Finset.sum_biUnion (fun x _ y _ hxy ↦ P.disjoint hxy)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl (hpart i)

/-- 图的全部真实边分为岸内、跨岸，以及各分块的岸内三类。 -/
theorem edgeCount_eq (P : TuttePartition G Z ι) :
    (G.edgeFinset.card : ℤ) =
      insideEdges G Z + edgesBetween G Z (univ \ Z) +
        ∑ i, insideEdges G (P.blocks i) := by
  have splitRight (A : Finset V) :
      edgesBetween G A univ =
        edgesBetween G A (univ \ Z) + edgesBetween G A Z := by
    unfold edgesBetween
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦
      (neighboursIn_sdiff_add G (subset_univ Z) v).symm
  have hsplit : edgesBetween G univ univ =
      edgesBetween G (univ \ Z) univ + edgesBetween G Z univ := by
    rw [edgesBetween_comm G (univ \ Z) univ, edgesBetween_comm G Z univ]
    exact splitRight univ
  rw [splitRight (univ \ Z), splitRight Z,
    edgesBetween_comm G (univ \ Z) Z, P.edgesBetween_complement_eq] at hsplit
  rw [← twice_edgeCount] at hsplit
  simp_rw [← twice_insideEdges] at hsplit
  rw [← Finset.mul_sum] at hsplit
  omega

theorem card_eq (P : TuttePartition G Z ι) :
    ((Fintype.card V : ℕ) : ℤ) = (Z.card : ℤ) + ∑ i, ((P.blocks i).card : ℤ) := by
  have hb := Finset.card_biUnion (s := (univ : Finset ι)) (t := P.blocks)
    (fun x _ y _ hxy ↦ P.disjoint hxy)
  rw [P.cover] at hb
  have hz := Finset.card_sdiff_add_card_eq_card (subset_univ Z)
  rw [hb, Finset.card_univ] at hz
  exact_mod_cast hz.symm.trans (Nat.add_comm _ _)

/-- 在奇块容量上附加岸点数，得到每一个颜色匹配都不能超过的整数。 -/
noncomputable def ceiling (P : TuttePartition G Z ι) : ℤ :=
  (Z.card : ℤ) + ∑ i, (((P.blocks i).card : ℤ) - 1) / 2

theorem twice_ceiling (P : TuttePartition G Z ι)
    (hodd : ∀ i, Odd ((P.blocks i).card)) :
    2 * P.ceiling = (Fintype.card V : ℤ) - ((Fintype.card ι : ℤ) - Z.card) := by
  have hs : ∑ i, (2 * ((((P.blocks i).card : ℤ) - 1) / 2)) =
      (∑ i, ((P.blocks i).card : ℤ)) - Fintype.card ι := by
    have h (i : ι) : 2 * ((((P.blocks i).card : ℤ) - 1) / 2) =
        (((P.blocks i).card : ℤ) - 1) := by
      obtain ⟨d, hd⟩ := hodd i
      omega
    simp_rw [h]
    simp [Finset.sum_sub_distrib]
  rw [← Finset.mul_sum] at hs
  unfold ceiling
  have := P.card_eq
  omega

/-- 真色表在每一个诱导奇块上的内部匹配不超过该块的匹配容量。 -/
theorem colour_inside_le {k : ℕ} (φ : ProperEdgeColouring H k)
    (c : Fin k) (C : Finset V) (hodd : Odd C.card) :
    insideEdges (φ.retainedGraph {c}) C ≤ ((C.card : ℤ) - 1) / 2 := by
  have hn : 0 ≤ φ.colourSlots C c := by
    unfold ProperEdgeColouring.colourSlots edgesBetween neighboursIn
    positivity
  have h := φ.colourSlots_add_internal C c
  change φ.colourSlots C c + edgesBetween (φ.retainedGraph {c}) C C = C.card at h
  rw [← twice_insideEdges] at h
  obtain ⟨t, ht⟩ := hodd
  omega

/-- 同一实际色表的单色亏额恒等式，使用物理缺色点和真实诱导边。 -/
theorem colour_gap_eq (P : TuttePartition G Z ι) (h : H ≤ G)
    {k : ℕ} (φ : ProperEdgeColouring H k) (c : Fin k) :
    P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ) =
      ((Z.filter (φ.Missing · c)).card : ℤ) + insideEdges (φ.retainedGraph {c}) Z +
        ∑ i, ((((P.blocks i).card : ℤ) - 1) / 2 -
          insideEdges (φ.retainedGraph {c}) (P.blocks i)) := by
  let A := φ.retainedGraph {c}
  have hcount := (P.mono ((φ.retainedGraph_le {c}).trans h)).edgeCount_eq
  change (A.edgeFinset.card : ℤ) =
    insideEdges A Z + edgesBetween A Z (univ \ Z) +
      ∑ i, insideEdges A (P.blocks i) at hcount
  have hZ : (((Z.filter (φ.Missing · c)).card : ℤ) + edgesBetween A Z (univ \ Z)) +
      2 * insideEdges A Z = (Z.card : ℤ) := by
    simpa only [A, ProperEdgeColouring.colourSlots, insideEdges,
      sum_neighboursIn_eq_two_induced_edges] using φ.colourSlots_add_internal Z c
  unfold ceiling
  rw [Finset.sum_sub_distrib]
  dsimp [A] at hcount hZ
  omega

theorem colour_gap_nonneg (P : TuttePartition G Z ι) (h : H ≤ G)
    (hodd : ∀ i, Odd ((P.blocks i).card)) {k : ℕ}
    (φ : ProperEdgeColouring H k) (c : Fin k) :
    0 ≤ P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ) := by
  rw [P.colour_gap_eq h φ c]
  refine add_nonneg (by unfold insideEdges; positivity) (Finset.sum_nonneg ?_)
  intro i _
  exact sub_nonneg.mpr (colour_inside_le φ c (P.blocks i) (hodd i))

/-- 逐色使用相同物理边分割，得到色类大小的总和。 -/
theorem sum_colour_edgeCount {k : ℕ} (φ : ProperEdgeColouring H k) :
    (∑ c : Fin k, ((φ.retainedGraph {c}).edgeFinset.card : ℤ)) = H.edgeFinset.card := by
  have hh : edgesBetween H univ univ =
      ∑ c : Fin k, edgesBetween (φ.retainedGraph {c}) univ univ := by
    unfold edgesBetween
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by
      simpa only [φ.retainedGraph_univ] using φ.neighboursIn_retained_partition univ univ v
  simp_rw [← twice_edgeCount] at hh
  rw [← Finset.mul_sum] at hh
  omega

theorem sum_colour_gap (P : TuttePartition G Z ι)
    {k : ℕ} (φ : ProperEdgeColouring H k) :
    ∑ c : Fin k, (P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ)) =
      (k : ℤ) * P.ceiling - H.edgeFinset.card := by
  simp [Finset.sum_sub_distrib, sum_colour_edgeCount φ]



private theorem degreeSum_shore (G : SimpleGraph V) (Z : Finset V) :
    edgesBetween G Z univ = edgesBetween G Z (univ \ Z) + 2 * insideEdges G Z := by
  unfold edgesBetween
  rw [twice_insideEdges G Z, edgesBetween, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦
    (neighboursIn_sdiff_add G (Finset.subset_univ Z) v).symm

/-- 岸点缺度、岸内边和各块容量亏额给出颜色总匹配容量与实际边数之差。 -/
theorem ceiling_gap_eq (P : TuttePartition G Z ι) (r : ℕ) :
    (r : ℤ) * P.ceiling - (G.edgeFinset.card : ℤ) =
      (r : ℤ) * Z.card - edgesBetween G Z univ + insideEdges G Z +
        (∑ i, ((r : ℤ) * ((((P.blocks i).card : ℤ) - 1) / 2) -
          insideEdges G (P.blocks i))) := by
  unfold ceiling
  simp only [Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, degreeSum_shore, P.edgeCount_eq]
  ring

/-- 原图总缺度由岸亏额和真实分块的内部缺额精确给出。 -/
theorem vertex_deficit_eq (P : TuttePartition G Z ι) {r : ℕ}
    (hodd : ∀ i, Odd ((P.blocks i).card)) :
    let d := (r : ℤ) * Z.card - edgesBetween G Z univ
    let U := ∑ i, ((r : ℤ) * ((((P.blocks i).card : ℤ) - 1) / 2) -
      insideEdges G (P.blocks i))
    (r : ℤ) * Fintype.card V - 2 * (G.edgeFinset.card : ℤ) =
      (r : ℤ) * ((Fintype.card ι : ℤ) - Z.card) + 2 * (d + insideEdges G Z + U) := by
  dsimp only
  rw [← P.ceiling_gap_eq r]
  have hc := P.twice_ceiling hodd
  linear_combination -(r : ℤ) * hc

theorem card_delete_edge_add_one (G : SimpleGraph V) {x y : V} (hxy : G.Adj x y) :
    (((G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset.card : ℕ) : ℤ) + 1 =
      (G.edgeFinset.card : ℤ) := by
  have hn : s(x, y) ∈ G.edgeFinset := by
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  have hEq : (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeFinset =
      G.edgeFinset.erase s(x, y) := by
    ext e
    simp [SimpleGraph.edgeSet_deleteEdges, Finset.mem_erase, and_comm]
  rw [hEq]
  exact_mod_cast Finset.card_erase_add_one hn

/-- 任意实际真删边表的总缺额等于岸亏额与奇块缺额之和加一。 -/
theorem total_colour_gap_deleted_edge (P : TuttePartition G Z ι)
    {r : ℕ} {x y : V} (hxy : G.Adj x y)
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) r) :
    ∑ c : Fin r, (P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ)) =
      (r : ℤ) * Z.card - edgesBetween G Z univ + insideEdges G Z +
        (∑ i, ((r : ℤ) * ((((P.blocks i).card : ℤ) - 1) / 2) -
          insideEdges G (P.blocks i))) + 1 := by
  rw [← P.ceiling_gap_eq r, P.sum_colour_gap]
  have h := card_delete_edge_add_one G hxy
  simp only [edgeFinset_card_eq_natCard] at h ⊢
  omega

end TuttePartition

end Main7