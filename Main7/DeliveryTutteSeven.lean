import Main7.DeliveryTutteBarrier

open Finset
open Classical
open scoped BigOperators

namespace Main7.TuttePartition

variable {V ι : Type*} [Fintype V] [Fintype ι]
variable {G : SimpleGraph V} {Z : Finset V}

/-- 对偶阶七色删边表，正障碍的亏额恰为二，七色总匹配亏额至多四。 -/
theorem even_small_seven_gap (P : TuttePartition G Z ι)
    (hodd : ∀ i, Odd ((P.blocks i).card))
    (hpositive : Z.card < Fintype.card ι)
    (heven : Even (Fintype.card V)) (hsmall : Fintype.card V ≤ 22)
    (hd : 2 * (Nat.card G.edgeSet : ℤ) = 6 * (Fintype.card V : ℤ) + 2)
    {x y : V} (hxy : G.Adj x y)
    (φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) 7) :
    ((Fintype.card ι : ℤ) - Z.card = 2) ∧
      (∑ c : Fin 7, (P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ))) ≤ 4 := by
  let T := ∑ c : Fin 7, (P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ))
  change _ ∧ T ≤ 4
  have hc := P.twice_ceiling hodd
  have hg : T = 7 * P.ceiling -
      (Nat.card (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeSet : ℤ) := by
    simpa only [T, edgeFinset_card_eq_natCard, Nat.cast_ofNat] using P.sum_colour_gap φ
  have hn : 0 ≤ T :=
    Finset.sum_nonneg (fun c _ ↦ P.colour_gap_nonneg (G.deleteEdges_le _) hodd φ c)
  have hcard : (Nat.card (G.deleteEdges ({s(x, y)} : Set (Sym2 V))).edgeSet : ℤ) + 1 =
      (Nat.card G.edgeSet : ℤ) := by
    simpa only [edgeFinset_card_eq_natCard] using card_delete_edge_add_one G hxy
  obtain ⟨t, ht⟩ := heven
  omega

/-- 偶阶低荷图若无完美匹配，取得亏额二的实奇块。入口只需一个实际删根七色见证。 -/
theorem exists_odd_partition_for_even_small (G : SimpleGraph V)
    (heven : Even (Fintype.card V)) (hsmall : Fintype.card V ≤ 22)
    (hd : 2 * (Nat.card G.edgeSet : ℤ) = 6 * (Fintype.card V : ℤ) + 2)
    (hroot : ∃ x y : V, G.Adj x y ∧
      HasKColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) 7)
    (hn : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ Z₀ Z : Finset V,
      let ι := ((⊤ : G.Subgraph).deleteVerts (↑Z₀ : Set V)).coe.ConnectedComponent
      ∃ P : TuttePartition G Z ι,
        (∀ i, Odd ((P.blocks i).card)) ∧
        ((Fintype.card ι : ℤ) - Z.card = 2) ∧
        ∀ {x y : V}, G.Adj x y →
          ∀ φ : ProperEdgeColouring (G.deleteEdges ({s(x, y)} : Set (Sym2 V))) 7,
            (∑ c : Fin 7, (P.ceiling - ((φ.retainedGraph {c}).edgeFinset.card : ℤ))) ≤ 4 := by
  obtain ⟨Z₀, Z, P, hodd, hpos⟩ := exists_odd_of_no_perfectMatching G hn
  obtain ⟨x, y, hxy, ⟨φ⟩⟩ := hroot
  have ht := P.even_small_seven_gap hodd hpos heven hsmall hd hxy φ
  refine ⟨Z₀, Z, P, hodd, ht.1, ?_⟩
  intro a b hab ψ
  exact (P.even_small_seven_gap hodd hpos heven hsmall hd hab ψ).2

end Main7.TuttePartition

#print axioms Main7.TuttePartition.even_small_seven_gap
#print axioms Main7.TuttePartition.exists_odd_partition_for_even_small