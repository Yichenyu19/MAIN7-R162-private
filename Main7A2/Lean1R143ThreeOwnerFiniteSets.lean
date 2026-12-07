import Mathlib.Tactic

open Finset
namespace Main7A2.Lean1R143.ThreeOwnerArithmetic
variable {V : Type*} [DecidableEq V]

/-- The three exclusive single-owner regions. -/
def SingleRegion (A B C : Finset V) (w : V) : Prop :=
  (w ∈ A ∧ w ∉ B ∧ w ∉ C) ∨
  (w ∈ B ∧ w ∉ A ∧ w ∉ C) ∨
  (w ∈ C ∧ w ∉ A ∧ w ∉ B)

theorem unique_support_count (A B C D : Finset V)
    (hD : ∀ w ∈ D, SingleRegion A B C w) :
    D.card = (A ∩ D).card + (B ∩ D).card + (C ∩ D).card := by
  classical
  have he : (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) = D := by
    ext w
    simp only [mem_union,mem_inter]
    constructor
    · tauto
    · intro hw
      have h := hD w hw
      unfold SingleRegion at h
      tauto
  have hab : Disjoint (A ∩ D) (B ∩ D) := by
    apply disjoint_left.mpr
    intro w ha hb
    simp only [mem_inter] at ha hb
    have h := hD w ha.2
    unfold SingleRegion at h
    tauto
  have habc : Disjoint ((A ∩ D) ∪ (B ∩ D)) (C ∩ D) := by
    apply disjoint_left.mpr
    intro w h hC
    simp only [mem_union,mem_inter] at h hC
    have hh := hD w hC.2
    unfold SingleRegion at hh
    tauto
  calc
    D.card = ((A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D)).card := congrArg Finset.card he.symm
    _ = _ := by rw [card_union_of_disjoint habc,card_union_of_disjoint hab]

/-- A row with no triple supports decomposes into private,
mixed, and the two physical pair-support sets. Here P and M
are the global private and mixed support sets, respectively.
There are no numerical assumptions about the row sizes. -/
theorem three_support_row_card (A B C P M : Finset V)
    (hPM : Disjoint P M)
    (hSingle : ∀ w, w ∈ P ∪ M ↔ SingleRegion A B C w)
    (hNoTriple : ∀ w ∈ A, w ∈ B → w ∈ C → False) :
    A.card = (A ∩ P).card + (A ∩ M).card +
      (A ∩ B).card + (A ∩ C).card := by
  classical
  have hU : (A ∩ P) ∪ (A ∩ M) ∪ (A ∩ B) ∪ (A ∩ C) = A := by
    ext w
    have hh := hSingle w
    simp only [mem_union,mem_inter,SingleRegion] at hh ⊢
    tauto
  have hp : Disjoint (A ∩ P) (A ∩ M) := by
    apply disjoint_left.mpr
    intro w h h'
    exact disjoint_left.mp hPM (mem_inter.mp h).2 (mem_inter.mp h').2
  have hb : Disjoint ((A ∩ P) ∪ (A ∩ M)) (A ∩ B) := by
    apply disjoint_left.mpr
    intro w h h'
    have hh := hSingle w
    simp only [mem_union,mem_inter,SingleRegion] at h h' hh
    tauto
  have hc : Disjoint (((A ∩ P) ∪ (A ∩ M)) ∪ (A ∩ B)) (A ∩ C) := by
    apply disjoint_left.mpr
    intro w h h'
    have hh := hSingle w
    simp only [mem_union,mem_inter,SingleRegion] at h h' hh
    have h3 : ¬ (w ∈ A ∧ w ∈ B ∧ w ∈ C) := by
      rintro ⟨ha,hb,hc⟩
      exact hNoTriple w ha hb hc
    tauto
  calc
    A.card = ((A ∩ P) ∪ (A ∩ M) ∪ (A ∩ B) ∪ (A ∩ C)).card := congrArg Finset.card hU.symm
    _ = _ := by rw [card_union_of_disjoint hc,card_union_of_disjoint hb,card_union_of_disjoint hp]

/-- All three row equations and both global unique-support counts
follow from the same physical partition. -/
theorem three_support_counts (A B C P M : Finset V)
    (hPM : Disjoint P M)
    (hSingle : ∀ w, w ∈ P ∪ M ↔ SingleRegion A B C w)
    (hNoTriple : ∀ w ∈ A, w ∈ B → w ∈ C → False) :
    (A.card = (A ∩ P).card + (A ∩ M).card + (A ∩ B).card + (A ∩ C).card) ∧
    (B.card = (B ∩ P).card + (B ∩ M).card + (A ∩ B).card + (B ∩ C).card) ∧
    (C.card = (C ∩ P).card + (C ∩ M).card + (A ∩ C).card + (B ∩ C).card) ∧
    P.card = (A ∩ P).card + (B ∩ P).card + (C ∩ P).card ∧
    M.card = (A ∩ M).card + (B ∩ M).card + (C ∩ M).card := by
  classical
  have hB (w : V) : w ∈ P ∪ M ↔ SingleRegion B A C w := by
    rw [hSingle]
    unfold SingleRegion
    tauto
  have hC (w : V) : w ∈ P ∪ M ↔ SingleRegion C A B w := by
    rw [hSingle]
    unfold SingleRegion
    tauto
  refine ⟨three_support_row_card A B C P M hPM hSingle hNoTriple,?_,?_,?_,?_⟩
  · simpa only [inter_comm B A] using
      three_support_row_card B A C P M hPM hB
        (fun w hb ha hc => hNoTriple w ha hb hc)
  · simpa only [inter_comm C A,inter_comm C B] using
      three_support_row_card C A B P M hPM hC
        (fun w hc ha hb => hNoTriple w ha hb hc)
  · exact unique_support_count A B C P (fun w hw => (hSingle w).1 (mem_union_left _ hw))
  · exact unique_support_count A B C M (fun w hw => (hSingle w).1 (mem_union_right _ hw))

/-- Cardinality of three disjoint mark rows. -/
theorem three_disjoint_row_count (A B C : Finset V)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  have h : Disjoint (A ∪ B) C := by
    apply disjoint_left.mpr
    intro v hv hc
    rcases mem_union.mp hv with ha | hb
    · exact disjoint_left.mp hac ha hc
    · exact disjoint_left.mp hbc hb hc
  rw [card_union_of_disjoint h,card_union_of_disjoint hab]

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.three_support_counts
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.three_disjoint_row_count
