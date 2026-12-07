import Main7A2.R55CFrequencyRestore

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every shared full row loses exactly its two owner edges. -/
theorem r56c_double_core_degree {x y v : V} (hxy : x ≠ y)
    (ex : G.Adj x v) (ey : G.Adj y v) (hv : G.degree v = 7)
    [DecidableRel (doubleStarCore G x y).Adj] :
    (doubleStarCore G x y).degree v = 5 := by
  classical
  have he : (doubleStarCore G x y).neighborFinset v =
      ((G.neighborFinset v).erase x).erase y := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,mem_erase]
    change ((G.Adj v w ∧ v ≠ x ∧ w ≠ x) ∧ v ≠ y ∧ w ≠ y) ↔ _
    have hx := ex.ne.symm
    have hy := ey.ne.symm
    tauto
  have hy : y ∈ (G.neighborFinset v).erase x :=
    mem_erase.mpr ⟨hxy.symm,(G.mem_neighborFinset v y).2 ey.symm⟩
  have h := congrArg Finset.card he
  rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem hy,
    card_erase_of_mem ((G.mem_neighborFinset v x).2 ex.symm),
    SimpleGraph.card_neighborFinset_eq_degree,hv] at h
  omega

/-- The exact two labels exhaust all vacancies in a full shared row. -/
theorem r56c_full_row_exact {x y v : V} (hxy : x ≠ y)
    (ex : G.Adj x v) (ey : G.Adj y v) (hv : G.degree v = 7)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    {a b : Fin 7} (hab : a ≠ b) (ha : φ.Missing v a) (hb : φ.Missing v b) :
    ∀ c, φ.Missing v c ↔ c ∈ ({a,b}:Finset (Fin 7)) := by
  classical
  have h := φ.degree_retained_add_missing univ v
  have he : (φ.retainedGraph univ).degree v = (doubleStarCore G x y).degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,φ.retainedGraph_univ]
  rw [he,r56c_double_core_degree hxy ex ey hv] at h
  simp only [card_univ,Fintype.card_fin] at h
  have hs : ({a,b}:Finset (Fin 7)) ⊆ φ.retainedMissing univ v := by
    intro c hc
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hc with rfl | hc
    · exact ha
    · rw [mem_singleton.mp hc]
      exact hb
  have hEq := eq_of_subset_of_card_le hs (by rw [card_pair hab]; omega)
  intro c
  rw [hEq]
  simp [retainedMissing]

/-- Two physical owner label maps with a single exceptional repeat.
The rows with any non-root colour have capacity two. -/
theorem r56c_row_frequency {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → Fin 7) (q : I) (β : Fin 7)
    (haq : a q = β) (ha : ∀ i j, i ≠ q → j ≠ q → i ≠ j → a i ≠ a j)
    (hb : Function.Injective b) (c : Fin 7) :
    (RowOrientation.occurs (fun i => ({a i,b i}:Finset (Fin 7))) c).card ≤
      (if c = β then 3 else 2) := by
  classical
  let A : Finset I := univ.filter (fun i => a i = c ∧ i ≠ q)
  let B : Finset I := univ.filter (fun i => b i = c)
  have hA : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra hn
    exact ha i j (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2 hn
      ((mem_filter.mp hi).2.1.trans (mem_filter.mp hj).2.1.symm)
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact hb ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  let C := RowOrientation.occurs (fun i => ({a i,b i}:Finset (Fin 7))) c
  have hsub : C ⊆ A ∪ B ∪ (if c = β then {q} else ∅) := by
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [mem_insert,mem_singleton] at h
    rcases h with h | h
    · by_cases hiq : i = q
      · subst i
        have he := h.trans haq
        simp [he]
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h.symm,hiq⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h.symm⟩))
  have hh := card_le_card hsub
  have hAB := card_union_le A B
  have hABC := card_union_le (A ∪ B) (if c = β then {q} else ∅)
  change C.card ≤ _ 
  split <;> rename_i hc
  · simp [hc] at hABC hh
    omega
  · simp [hc] at hABC hh
    omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r56c_double_core_degree
#print axioms Main7A2.AuditSpecial.r56c_full_row_exact
#print axioms Main7A2.AuditSpecial.r56c_row_frequency
