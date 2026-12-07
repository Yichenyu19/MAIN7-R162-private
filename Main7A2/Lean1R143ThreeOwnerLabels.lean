import Main7A2.Lean1R143ThreeOwnerFiniteSets

open Finset
namespace Main7A2.Lean1R143.ThreeOwnerArithmetic
variable {V : Type*} [DecidableEq V]

/-- The exact one-owner column predicate for three distinct labels. -/
theorem three_label_filter_card_one {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : V → Prop) [DecidablePred p] :
    (({x,y,z}:Finset V).filter p).card = 1 ↔
      (p x ∧ ¬ p y ∧ ¬ p z) ∨
      (p y ∧ ¬ p x ∧ ¬ p z) ∨
      (p z ∧ ¬ p x ∧ ¬ p y) := by
  classical
  by_cases px : p x <;> by_cases py : p y <;> by_cases pz : p z <;>
    simp [Finset.filter_insert,Finset.filter_singleton,px,py,pz,
      hxy,hxz,hyz,hxy.symm,hxz.symm,hyz.symm]

/-- The exact three-label enumeration, with all pairwise
distinctness witnesses retained. -/
theorem card_three_labels (T : Finset V) (hT : T.card = 3) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T = {x,y,z} := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have hrest : (T.erase x).card = 2 := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y,z,hyz,he⟩ := card_eq_two.mp hrest
  have hy : y ∈ T.erase x := by rw [he]; simp
  have hz : z ∈ T.erase x := by rw [he]; simp
  refine ⟨x,y,z,(mem_erase.mp hy).1.symm,(mem_erase.mp hz).1.symm,hyz,?_⟩
  rw [← he,insert_erase hx]

/-- Set-level translation of one physical owner, including
an independent column eligibility predicate. -/
theorem three_label_single_region {x y z : V}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (p : V → Prop) [DecidablePred p] (eligible : Prop)
    (A B C : Finset V) (w : V)
    (ha : w ∈ A ↔ p x ∧ eligible)
    (hb : w ∈ B ↔ p y ∧ eligible)
    (hc : w ∈ C ↔ p z ∧ eligible) :
    (eligible ∧ (({x,y,z}:Finset V).filter p).card = 1) ↔
      SingleRegion A B C w := by
  rw [three_label_filter_card_one hxy hxz hyz]
  unfold SingleRegion
  rw [ha,hb,hc]
  tauto

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.three_label_filter_card_one
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.card_three_labels
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.three_label_single_region
