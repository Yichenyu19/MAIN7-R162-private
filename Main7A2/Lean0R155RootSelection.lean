import Main7.Basic

open Finset Main7
noncomputable section
namespace Main7A2.Lean0R155
variable {V : Type*} [DecidableEq V]

private theorem disjoint_inter_budget (A B C : Finset V)
    (h : ∀ q∈A, q∈B → q∉C) :
    (A∩B).card+(A∩C).card≤A.card := by
  have hd : Disjoint (A∩B) (A∩C) := disjoint_left.mpr (fun q hq hq' =>
    h q (mem_inter.mp hq).1 (mem_inter.mp hq).2 (mem_inter.mp hq').2)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset inter_subset_left inter_subset_left)

/-- Three quartic rows and one five-row, with column multiplicity at most
two: choose an exposed quartic such that both the exposed/five pair
and the remaining quartic pair have overlap at most two.
No per-quartic shared-support bound is needed. -/
theorem choose_exposed_row (A B C X : Finset V)
    (ha : A.card=4) (hb : B.card=4) (hc : C.card=4) (hx : X.card=5)
    (habc : ∀ q∈A, q∈B → q∉C)
    (habx : ∀ q∈A, q∈B → q∉X)
    (hacx : ∀ q∈A, q∈C → q∉X)
    (hbcx : ∀ q∈B, q∈C → q∉X) :
    ((A∩X).card≤2 ∧ (B∩C).card≤2) ∨
    ((B∩X).card≤2 ∧ (A∩C).card≤2) ∨
    ((C∩X).card≤2 ∧ (A∩B).card≤2) := by
  have h1 := disjoint_inter_budget A B X habx
  have h2 := disjoint_inter_budget A C X hacx
  have h3 := disjoint_inter_budget B A C (fun q hB hA => habc q hA hB)
  have h4 := disjoint_inter_budget C A B (fun q hC hA hB => habc q hA hB hC)
  have h5 := disjoint_inter_budget B C X hbcx
  have h6 := disjoint_inter_budget X A B (fun q hX hA hB => habx q hA hB hX)
  rw [inter_comm B A] at h3
  rw [inter_comm C A, inter_comm C B] at h4
  rw [inter_comm X A,inter_comm X B] at h6
  by_cases hAB : (A∩B).card≤2
  · by_cases hAC : (A∩C).card≤2
    · by_cases hBC : (B∩C).card≤2
      · by_cases hAX : (A∩X).card≤2
        · exact Or.inl ⟨hAX,hBC⟩
        · exact Or.inr (Or.inl ⟨by omega,hAC⟩)
      · exact Or.inr (Or.inl ⟨by omega,hAC⟩)
    · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩

end Main7A2.Lean0R155
#print axioms Main7A2.Lean0R155.choose_exposed_row
