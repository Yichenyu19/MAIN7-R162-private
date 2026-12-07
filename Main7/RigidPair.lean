import Main7.KempeCapacity

namespace Main7.ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- 两点在可交换色表族中总缺相同颜色时，互换一呈一缺二色的分量同时包含两点。 -/
theorem rigidPair_reachable
    {Family : ProperEdgeColouring G k → Prop}
    (closed : ∀ {ψ}, Family ψ → ∀ a b root, Family (ψ.kempeSwap a b root))
    (φ : ProperEdgeColouring G k) (hφ : Family φ) {u v : V} {a b : Fin k}
    (equalMissing : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing v c)
    (present : ¬ φ.Missing u a) (missing : φ.Missing u b) :
    (φ.twoColour a b).Reachable u v := by
  by_contra separated
  let ψ := φ.kempeSwap a b u
  have hψ : Family ψ := closed hφ a b u
  have moved : ψ.Missing u a :=
    (φ.missing_kempeSwap a b a u u SimpleGraph.Reachable.rfl).2 (by simpa using missing)
  have target : ψ.Missing v a := (equalMissing ψ hψ a).1 moved
  have old : φ.Missing v a :=
    (φ.missing_kempeSwap_of_not_reachable a b a u v separated).1 target
  exact present ((equalMissing φ hφ a).2 old)

/-- 有一色且缺另一色的点在真实双色分量中恰为一次顶点。 -/
theorem kempeComponent_degree_one_of_present_missing [Fintype V]
    (φ : ProperEdgeColouring G k) (a b : Fin k)
    (C : (φ.twoColour a b).ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] (v : C)
    (present : ¬ φ.Missing (v : V) a) (missing : φ.Missing (v : V) b) :
    C.toSimpleGraph.degree v = 1 := by
  classical
  have existsEdge : ∃ (w : V) (h : G.Adj (v : V) w), φ.colour h = a := by
    by_contra absent
    apply present
    intro w hw hcolour
    exact absent ⟨w, hw, hcolour⟩
  obtain ⟨w, hEdge, hColour⟩ := existsEdge
  have hTwo : (φ.twoColour a b).Adj (v : V) w := ⟨hEdge, .inl hColour⟩
  let wC : C := ⟨w, C.mem_supp_of_adj_mem_supp v.property hTwo⟩
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨wC, hTwo, ?_⟩
  intro z h
  apply Subtype.ext
  obtain ⟨hz, (ha | hb)⟩ := h
  · by_contra different
    exact φ.proper hz hEdge different (ha.trans hColour.symm)
  · exact False.elim (missing hz hb)

/-- 对刚性端点对作一次真交换时，保持第三点的全部原边颜色，只需第三点缺目标色。 -/
theorem rigidPair_swap_preserves_incident
    [Fintype V]
    {Family : ProperEdgeColouring G k → Prop}
    (closed : ∀ {ψ}, Family ψ → ∀ a b root, Family (ψ.kempeSwap a b root))
    (φ : ProperEdgeColouring G k) (hφ : Family φ) {u v z : V} {a b : Fin k}
    (equalMissing : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing v c)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (present : ¬ φ.Missing u a) (missing : φ.Missing u b) (zMissing : φ.Missing z b)
    {w : V} (e : G.Adj z w) : (φ.kempeSwap a b u).colour e = φ.colour e := by
  classical
  by_cases zMisses : φ.Missing z a
  · by_cases hr : (φ.twoColour a b).Reachable u z
    · rw [φ.kempeSwap_colour_of_reachable a b e hr,
        Equiv.swap_apply_of_ne_of_ne (zMisses e) (zMissing e)]
    · exact φ.kempeSwap_colour_of_not_reachable a b e hr
  have rv := rigidPair_reachable closed φ hφ equalMissing present missing
  have vPresent : ¬ φ.Missing v a := fun hv ↦ present ((equalMissing φ hφ a).2 hv)
  have vMissing : φ.Missing v b := (equalMissing φ hφ b).1 missing
  apply φ.kempeSwap_colour_of_not_reachable a b e
  intro rz
  let H := φ.twoColour a b
  let C := H.connectedComponentMk u
  let _ : Fintype C := Fintype.ofFinite C
  let uC : C := ⟨u, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  let vC : C := ⟨v, (C.mem_supp_iff v).2 (SimpleGraph.ConnectedComponent.eq.mpr rv.symm)⟩
  let zC : C := ⟨z, (C.mem_supp_iff z).2 (SimpleGraph.ConnectedComponent.eq.mpr rz.symm)⟩
  have hdu := kempeComponent_degree_one_of_present_missing φ a b C uC present missing
  have hdv := kempeComponent_degree_one_of_present_missing φ a b C vC vPresent vMissing
  have hdz := kempeComponent_degree_one_of_present_missing φ a b C zC zMisses zMissing
  have dUV : uC ≠ vC := fun h ↦ huv (congrArg Subtype.val h)
  have dUZ : uC ≠ zC := fun h ↦ huz (congrArg Subtype.val h)
  have dVZ : vC ≠ zC := fun h ↦ hvz (congrArg Subtype.val h)
  let three : Finset C := {uC, vC, zC}
  have hcard : three.card = 3 := by simp [three, dUV, dUZ, dVZ]
  have hsub : three ⊆ Finset.univ.filter (fun x : C ↦ C.toSimpleGraph.degree x = 1) := by
    intro x hx
    have heq : x = uC ∨ x = vC ∨ x = zC := by simpa only
      [three, Finset.mem_insert, Finset.mem_singleton] using hx
    rcases heq with (rfl | rfl | rfl) <;> simp [hdu, hdv, hdz]
  have hlow := Finset.card_le_card hsub
  have hhigh := φ.kempe_component_card_degree_one a b C
  omega

/-- 点的呈色有限集，与实际原边着色相对。 -/
noncomputable def usedColours (φ : ProperEdgeColouring G k) (v : V) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (fun c ↦ ¬ φ.Missing v c)

@[simp] theorem mem_usedColours (φ : ProperEdgeColouring G k) (v : V) (c : Fin k) :
    c ∈ φ.usedColours v ↔ ¬ φ.Missing v c := by
  classical
  simp [usedColours]

/-- 沿完整分量换色时，发起点的呈色集作一次真实替换。 -/
theorem usedColours_kempeSwap_root
    (φ : ProperEdgeColouring G k) (u : V) (a b : Fin k)
    (present : ¬ φ.Missing u a) (missing : φ.Missing u b) :
    (φ.kempeSwap a b u).usedColours u = insert b ((φ.usedColours u).erase a) := by
  have distinct : a ≠ b := fun h ↦ present (h ▸ missing)
  ext c
  rw [mem_usedColours, φ.missing_kempeSwap a b c u u SimpleGraph.Reachable.rfl]
  by_cases ca : c = a
  · subst c
    simp [Equiv.swap_apply_left, missing, distinct]
  by_cases cb : c = b
  · subst c
    simp [Equiv.swap_apply_right, present]
  · rw [Equiv.swap_apply_of_ne_of_ne ca cb]
    simp [ca, cb]

/-- 一步受保护的真实完整 Kempe 交换，在发起点换一呈一缺颜色。 -/
def ProtectedKempeSwap (u : V) (W : Set V)
    (χ ψ : ProperEdgeColouring G k) : Prop :=
  (∃ a b, ¬ χ.Missing u a ∧ χ.Missing u b ∧ ψ = χ.kempeSwap a b u) ∧
  (∀ z ∈ W, ∀ w (e : G.Adj z w), ψ.colour e = χ.colour e)

/-- 调开一对总缺色相同的点，并逐边保持所有受保护顶点的颜色。 -/
theorem rigidPair_exists_avoiding_colours [Fintype V]
    {Family : ProperEdgeColouring G k → Prop}
    (closed : ∀ {ψ}, Family ψ → ∀ a b root, Family (ψ.kempeSwap a b root))
    (φ : ProperEdgeColouring G k) (hφ : Family φ) {u v : V}
    (equalMissing : ∀ ψ, Family ψ → ∀ c, ψ.Missing u c ↔ ψ.Missing v c)
    (huv : u ≠ v) (W : Set V) (huW : u ∉ W) (hvW : v ∉ W)
    (B : Finset (Fin k))
    (colourBound : ∀ z ∈ W, ∀ c, ¬ φ.Missing z c → c ∈ B)
    (total : (φ.usedColours u).card + B.card ≤ k) :
    ∃ ψ : ProperEdgeColouring G k, Family ψ ∧
      Relation.ReflTransGen (ProtectedKempeSwap u W) φ ψ ∧
      (∀ z ∈ W, ∀ w (e : G.Adj z w), ψ.colour e = φ.colour e) ∧
      (∀ c ∈ B, ψ.Missing u c ∧ ψ.Missing v c) := by
  classical
  let OK (χ : ProperEdgeColouring G k) : Prop := Family χ ∧
    Relation.ReflTransGen (ProtectedKempeSwap u W) φ χ ∧
    (∀ z ∈ W, ∀ w (e : G.Adj z w), χ.colour e = φ.colour e) ∧
    (χ.usedColours u).card + B.card ≤ k
  let score (χ : ProperEdgeColouring G k) := (χ.usedColours u ∩ B).card
  have solution : ∃ n, ∃ χ, OK χ ∧ score χ = n :=
    ⟨score φ, φ, ⟨hφ, .refl, (fun _ _ _ _ ↦ rfl), total⟩, rfl⟩
  obtain ⟨χ, ⟨hχ, reachχ, unchanged, totalχ⟩, minimal⟩ := Nat.find_spec solution
  by_cases zero : Disjoint (χ.usedColours u) B
  · refine ⟨χ, hχ, reachχ, unchanged, ?_⟩
    intro c hc
    have miss : χ.Missing u c := by
      by_contra present
      exact Finset.disjoint_left.mp zero ((mem_usedColours χ u c).2 present) hc
    exact ⟨miss, (equalMissing χ hχ c).1 miss⟩
  obtain ⟨a, present, aB⟩ := Finset.not_disjoint_iff.mp zero
  have score_pos : 0 < score χ := Finset.card_pos.2 ⟨a, Finset.mem_inter.mpr ⟨present, aB⟩⟩
  have union_lt : (χ.usedColours u ∪ B).card < (Finset.univ : Finset (Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h := Finset.card_union_add_card_inter (χ.usedColours u) B
    change 0 < (χ.usedColours u ∩ B).card at score_pos
    omega
  obtain ⟨b, _, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card union_lt
  have bUsed : b ∉ χ.usedColours u := fun h ↦ fresh (Finset.mem_union_left B h)
  have bB : b ∉ B := fun h ↦ fresh (Finset.mem_union_right (χ.usedColours u) h)
  have missB : χ.Missing u b := by
    by_contra h
    exact bUsed ((mem_usedColours χ u b).2 h)
  let ψ := χ.kempeSwap a b u
  have step (z : V) (hz : z ∈ W) (w : V) (e : G.Adj z w) :
      ψ.colour e = χ.colour e := by
    apply rigidPair_swap_preserves_incident closed χ hχ equalMissing huv
    · exact fun h ↦ huW (h.symm ▸ hz)
    · exact fun h ↦ hvW (h.symm ▸ hz)
    · exact (mem_usedColours χ u a).1 present
    · exact missB
    · intro z' e' hc
      have actual : φ.colour e' = b := (unchanged z hz z' e').symm.trans hc
      exact bB (colourBound z hz b (fun absent ↦ absent e' actual))
  have changeUsed : ψ.usedColours u = insert b ((χ.usedColours u).erase a) :=
    usedColours_kempeSwap_root χ u a b ((mem_usedColours χ u a).1 present) missB
  have sizeUsed : (ψ.usedColours u).card = (χ.usedColours u).card := by
    have nonzero : 0 < (χ.usedColours u).card := Finset.card_pos.2 ⟨a, present⟩
    rw [changeUsed, Finset.card_insert_of_notMem, Finset.card_erase_of_mem present]
    · omega
    · exact fun h ↦ bUsed ((Finset.mem_erase.mp h).2)
  have reachψ : Relation.ReflTransGen (ProtectedKempeSwap u W) φ ψ :=
    reachχ.tail ⟨⟨a, b, (mem_usedColours χ u a).1 present, missB, rfl⟩, step⟩
  have OKψ : OK ψ :=
    ⟨closed hχ a b u, reachψ, (fun z hz w e ↦ (step z hz w e).trans (unchanged z hz w e)),
      sizeUsed.symm ▸ totalχ⟩
  have smaller : (ψ.usedColours u ∩ B) ⊂ (χ.usedColours u ∩ B) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro c hc
      obtain ⟨hc, hcB⟩ := Finset.mem_inter.mp hc
      rw [changeUsed, Finset.mem_insert] at hc
      rcases hc with rfl | h
      · exact False.elim (bB hcB)
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp h).2, hcB⟩
    · intro same
      have aNew : a ∈ ψ.usedColours u ∩ B := same.symm ▸ Finset.mem_inter.mpr ⟨present, aB⟩
      have aUsed := (Finset.mem_inter.mp aNew).1
      rw [changeUsed, Finset.mem_insert] at aUsed
      rcases aUsed with rfl | h
      · exact bB aB
      · exact (Finset.mem_erase.mp h).1 rfl
  have score_lt : score ψ < score χ := Finset.card_lt_card smaller
  have lower := Nat.find_min' solution ⟨ψ, OKψ, rfl⟩
  omega

end Main7.ProperEdgeColouring

