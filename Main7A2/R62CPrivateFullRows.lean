import Main7A2.R62CPrivateTripleTerminal
import Main7A2.R62CSpecificSaturatedPair
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A full vertex on only the first star loses exactly one leg. -/
theorem r62c_private_degree_left {x y v : V}
    (ex : G.Adj x v) (ey : ¬ G.Adj y v) (hvy : v ≠ y)
    (hv : G.degree v = 7) [DecidableRel (doubleStarCore G x y).Adj] :
    (doubleStarCore G x y).degree v = 6 := by
  classical
  have he : (doubleStarCore G x y).neighborFinset v =
      (G.neighborFinset v).erase x := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,mem_erase]
    change ((G.Adj v w ∧ v ≠ x ∧ w ≠ x) ∧ v ≠ y ∧ w ≠ y) ↔ _
    constructor
    · tauto
    · rintro ⟨hwx,e⟩
      exact ⟨⟨e,ex.ne.symm,hwx⟩,hvy,fun h => ey (h ▸ e.symm)⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,
    card_erase_of_mem ((G.mem_neighborFinset v x).2 ex.symm),
    SimpleGraph.card_neighborFinset_eq_degree,hv]

/-- A full vertex on only the second star also loses one leg. -/
theorem r62c_private_degree_right {x y v : V}
    (ex : ¬ G.Adj x v) (ey : G.Adj y v) (hvx : v ≠ x)
    (hv : G.degree v = 7) [DecidableRel (doubleStarCore G x y).Adj] :
    (doubleStarCore G x y).degree v = 6 := by
  classical
  have he : (doubleStarCore G x y).neighborFinset v =
      (G.neighborFinset v).erase y := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset,mem_erase]
    change ((G.Adj v w ∧ v ≠ x ∧ w ≠ x) ∧ v ≠ y ∧ w ≠ y) ↔ _
    constructor
    · tauto
    · rintro ⟨hwy,e⟩
      exact ⟨⟨e,hvx,fun h => ex (h ▸ e.symm)⟩,ey.ne.symm,hwy⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he,
    card_erase_of_mem ((G.mem_neighborFinset v y).2 ey.symm),
    SimpleGraph.card_neighborFinset_eq_degree,hv]

/-- Physical singleton missing row. -/
theorem r62c_singleton_missing_exact {H : SimpleGraph V}
    (φ : ProperEdgeColouring H 7) [DecidableRel H.Adj]
    {v : V} (hv : H.degree v = 6) {a : Fin 7} (ha : φ.Missing v a) :
    ∀ c, φ.Missing v c ↔ c = a := by
  classical
  have h := φ.degree_retained_add_missing univ v
  have he : (φ.retainedGraph univ).degree v = H.degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,φ.retainedGraph_univ]
  rw [he,hv,card_univ,Fintype.card_fin] at h
  have hs : ({a}:Finset (Fin 7)) ⊆ φ.retainedMissing univ v := by
    intro c hc
    rw [mem_singleton] at hc
    exact mem_filter.mpr ⟨mem_univ _,hc.symm ▸ ha⟩
  have hEq := eq_of_subset_of_card_le hs (by simp; omega)
  intro c
  have hh : c ∈ φ.retainedMissing univ v ↔ c = a := by rw [← hEq,mem_singleton]
  simpa [retainedMissing] using hh

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_private_degree_left
#print axioms Main7A2.AuditSpecial.r62c_private_degree_right
#print axioms Main7A2.AuditSpecial.r62c_singleton_missing_exact
