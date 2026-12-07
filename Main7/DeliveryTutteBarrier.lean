import Main7.DeliveryTuttePhysical

open Finset
open Classical
open scoped BigOperators

namespace Main7.TuttePartition

variable {V : Type*} [Fintype V]

/-- 用 Mathlib 的实际删岸分量构造物理分块，保留每块的顶点数。 -/
noncomputable def ofComponents (G : SimpleGraph V) (Z : Finset V) :
    TuttePartition G Z (((⊤ : G.Subgraph).deleteVerts (↑Z : Set V)).coe.ConnectedComponent) := by
  classical
  let D := (⊤ : G.Subgraph).deleteVerts (↑Z : Set V)
  have deleted (v : V) : v ∈ D.verts ↔ v ∉ Z := by
    simp [D]
  let blocks (i : D.coe.ConnectedComponent) : Finset V :=
    i.supp.toFinset.map (Function.Embedding.subtype (· ∈ D.verts))
  have hb (i : D.coe.ConnectedComponent) (v : V) :
      v ∈ blocks i ↔ ∃ h : v ∈ D.verts, (⟨v, h⟩ : D.verts) ∈ i.supp := by
    constructor
    · intro hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv
      exact ⟨w.property, by simpa using hw⟩
    · rintro ⟨hv, hi⟩
      exact Finset.mem_map.mpr ⟨⟨v, hv⟩, by simpa using hi, rfl⟩
  refine { blocks := blocks, disjoint := ?_, cover := ?_, noBetween := ?_ }
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    obtain ⟨hi, hvi⟩ := (hb i v).mp hvi
    obtain ⟨hj, hvj⟩ := (hb j v).mp hvj
    exact hij (SimpleGraph.ConnectedComponent.eq_of_common_vertex hvi hvj)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hvi⟩
      obtain ⟨hv, _⟩ := (hb i v).mp hvi
      exact (deleted v).mp hv
    · intro hv
      let w : D.verts := ⟨v, (deleted v).mpr hv⟩
      exact ⟨D.coe.connectedComponentMk w,
        (hb _ _).mpr ⟨w.property, rfl⟩⟩
  · intro i j hij x hx y hy he
    obtain ⟨hxD, hxi⟩ := (hb i x).mp hx
    obtain ⟨hyD, hyj⟩ := (hb j y).mp hy
    have hadj : D.coe.Adj ⟨x, hxD⟩ ⟨y, hyD⟩ := by
      apply SimpleGraph.Subgraph.Adj.coe
      apply SimpleGraph.Subgraph.deleteVerts_adj.mpr
      simpa using ⟨(deleted x).mp hxD, (deleted y).mp hyD, he⟩
    exact hij (SimpleGraph.ConnectedComponent.eq_of_common_vertex
      ((i.mem_supp_congr_adj hadj).mp hxi) hyj)

theorem card_ofComponents_block (G : SimpleGraph V) (Z : Finset V)
    (i : (((⊤ : G.Subgraph).deleteVerts (↑Z : Set V)).coe.ConnectedComponent)) :
    ((ofComponents G Z).blocks i).card = i.supp.ncard := by
  classical
  change (i.supp.toFinset.map (Function.Embedding.subtype _)).card = i.supp.ncard
  rw [Finset.card_map, ← Set.ncard_eq_toFinset_card']

variable {ι : Type*} [Fintype ι] {G : SimpleGraph V} {Z : Finset V}

private theorem outside (P : TuttePartition G Z ι) {i : ι} {v : V} (hv : v ∈ P.blocks i) :
    v ∉ Z := by
  have hm : v ∈ (univ : Finset ι).biUnion P.blocks :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv⟩
  rw [P.cover] at hm
  exact (Finset.mem_sdiff.mp hm).2

/-- 从每个偶块取一顶点入岸。其余顶点保持同一物理分块，全部块奇。 -/
theorem oddify (P : TuttePartition G Z ι)
    (hne : ∀ i, (P.blocks i).Nonempty) :
    ∃ Z' : Finset V, ∃ P' : TuttePartition G Z' ι,
      Z ⊆ Z' ∧ (∀ i, Odd ((P'.blocks i).card)) ∧
        Fintype.card ι - Z'.card =
          ((univ : Finset ι).filter (fun i ↦ Odd ((P.blocks i).card))).card - Z.card := by
  classical
  let rep (i : ι) : V := (hne i).choose
  have hrep (i : ι) : rep i ∈ P.blocks i := (hne i).choose_spec
  let E : Finset ι := univ.filter (fun i ↦ ¬ Odd ((P.blocks i).card))
  let X := E.image rep
  let Z' := Z ∪ X
  let new (i : ι) : Finset V := if i ∈ E then (P.blocks i).erase (rep i) else P.blocks i
  have hsub (i : ι) : new i ⊆ P.blocks i := by
    unfold new
    split_ifs
    · exact Finset.erase_subset _ _
    · exact fun _ h ↦ h
  have hZX : Disjoint Z X := by
    apply Finset.disjoint_left.mpr
    intro v hv hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact P.outside (hrep i) hv
  have hrepi : Function.Injective rep := by
    intro i j he
    by_contra hij
    exact Finset.disjoint_left.mp (P.disjoint hij) (hrep i) (he ▸ hrep j)
  have cardX : X.card = E.card := Finset.card_image_of_injective _ hrepi
  have cardZ : Z'.card = Z.card + E.card := by
    rw [Finset.card_union_of_disjoint hZX, cardX]
  have hcover : (univ : Finset ι).biUnion new = univ \ Z' := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hi⟩
      intro hv
      obtain hZ | hX := Finset.mem_union.mp hv
      · exact P.outside (hsub i hi) hZ
      · obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hX
        have h : i = j := by
          by_contra hn
          exact Finset.disjoint_left.mp (P.disjoint hn) (hsub i hi) (hji ▸ hrep j)
        subst j
        have hn : v ≠ rep i := by
          simpa [new, hj] using (Finset.mem_erase.mp (show v ∈ (P.blocks i).erase (rep i)
            by simpa [new, hj] using hi)).1
        exact hn hji.symm
    · intro hv
      have hvZ : v ∉ Z := fun he ↦ hv (Finset.mem_union_left _ he)
      have hvX : v ∉ X := fun he ↦ hv (Finset.mem_union_right _ he)
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (show v ∈ univ.biUnion P.blocks by
        rw [P.cover]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvZ⟩)
      refine ⟨i, ?_⟩
      by_cases hE : i ∈ E
      · have hvrep : v ≠ rep i := fun he ↦ hvX (Finset.mem_image.mpr ⟨i, hE, he.symm⟩)
        simpa [new, hE] using Finset.mem_erase.mpr ⟨hvrep, hi⟩
      · simpa [new, hE] using hi
  let P' : TuttePartition G Z' ι :=
    { blocks := new
      disjoint := fun _ _ hij ↦ Finset.disjoint_of_subset_left (hsub _)
        (Finset.disjoint_of_subset_right (hsub _) (P.disjoint hij))
      cover := hcover
      noBetween := fun i j hij x hx y hy ↦ P.noBetween i j hij x (hsub i hx) y (hsub j hy) }
  refine ⟨Z', P', Finset.subset_union_left, ?_, ?_⟩
  · intro i
    change Odd ((new i).card)
    by_cases hi : i ∈ E
    · have he : ¬ Odd ((P.blocks i).card) := (Finset.mem_filter.mp hi).2
      have hcard := Finset.card_erase_add_one (hrep i)
      have hpar := Nat.not_odd_iff_even.mp he
      rw [show new i = (P.blocks i).erase (rep i) by simp [new, hi]]
      exact Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ ↦ by obtain ⟨l, hl⟩ := hpar; omega)
    · have ho : Odd ((P.blocks i).card) := by simpa [E] using hi
      simpa [new, hi] using ho
  · rw [cardZ]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset ι)) (p := fun i ↦ Odd ((P.blocks i).card))
    rw [Finset.card_univ] at hcard
    change _ + E.card = _ at hcard
    omega

/-- 任意 Tutte 违例直接给正亏额物理奇块分割。无需选择最大障碍。 -/
theorem exists_odd_of_no_perfectMatching (G : SimpleGraph V)
    (hn : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ Z₀ Z : Finset V,
      let ι := ((⊤ : G.Subgraph).deleteVerts (↑Z₀ : Set V)).coe.ConnectedComponent
      ∃ P : TuttePartition G Z ι,
        (∀ i, Odd ((P.blocks i).card)) ∧ Z.card < Fintype.card ι := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Set V, G.IsTutteViolator S := by
    simpa only [SimpleGraph.tutte, not_forall, not_not] using hn
  let Z := S.toFinset
  have hZS : (↑Z : Set V) = S := Set.coe_toFinset _
  let D := (⊤ : G.Subgraph).deleteVerts (↑Z : Set V)
  let P := ofComponents G Z
  have hne (i : D.coe.ConnectedComponent) : (P.blocks i).Nonempty := by
    have h := (i.nonempty_supp).ncard_pos
    exact Finset.card_pos.mp (by simpa [P, card_ofComponents_block] using h)
  obtain ⟨Z', P', _, hodd, hdef⟩ := oddify P hne
  let A : Finset D.coe.ConnectedComponent :=
    univ.filter (fun i ↦ Odd ((P.blocks i).card))
  have hA : A.card = D.coe.oddComponents.ncard := by
    have hset : (↑A : Set D.coe.ConnectedComponent) = D.coe.oddComponents := by
      ext i
      simp [A, P, card_ofComponents_block]
    rw [← hset, Set.ncard_coe_finset]
  have hz : Z.card = S.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have ht : Z.card < A.card := by
    rw [hz, hA]
    unfold D
    rw [hZS]
    exact hS
  exact ⟨Z, Z', P', hodd, by change _ = A.card - _ at hdef; omega⟩

end Main7.TuttePartition
