import Main7A2.CrossGroupMixedRowExpansion
open Finset
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [DecidableEq V]

private theorem overlap_budget (A B C : Finset V)
    (h : Disjoint (A∩B) (A∩C)) :
    (A∩B).card+(A∩C).card=(A∩(B∪C)).card := by
  rw [← card_union_of_disjoint h]
  congr 1
  ext q
  simp only [mem_inter,mem_union]
  tauto

private theorem overlap_disjoint (A B C : Finset V)
    (h : ∀ q∈A, q∈B → q∉C) :
    Disjoint (A∩B) (A∩C) :=
  disjoint_left.mpr (fun q hq hq' => h q (mem_inter.mp hq).1
    (mem_inter.mp hq).2 (mem_inter.mp hq').2)

/-- The two-quartic full-high case: all pair unions have size at least six. -/
theorem two_quartic_pair_geometry (Q A B D : Finset V)
    (hQ : Q.card=7) (ha : A.card=4) (hb : B.card=4) (hd : D.card=5)
    (hAQ : A⊆Q) (hBQ : B⊆Q)
    (hab : (A∩B).card≤2)
    (hno : ∀ q∈A, q∈B → q∉D) :
    6≤(A∪B).card ∧ 6≤(A∪D).card ∧ 6≤(B∪D).card := by
  have hAB := card_union_add_card_inter A B
  have hAD := card_union_add_card_inter A D
  have hBD := card_union_add_card_inter B D
  have hU := card_le_card (union_subset hAQ hBQ)
  have h1 := overlap_budget A B D (overlap_disjoint A B D hno)
  have h2 := overlap_budget B A D (overlap_disjoint B A D (fun q hB hA => hno q hA hB))
  rw [inter_comm B A] at h2
  have h3 := card_le_card (inter_subset_left : A∩(B∪D)⊆A)
  have h4 := card_le_card (inter_subset_left : B∩(A∪D)⊆B)
  omega

/-- Three quartics use the entire shared-quartic budget: their pairwise
intersections each have exactly one element, since the three rows of
size four fit in nine columns. -/
theorem three_quartic_overlap_triangle (Q A B C : Finset V)
    (hQ : Q.card=9) (ha : A.card=4) (hb : B.card=4) (hc : C.card=4)
    (hAQ : A⊆Q) (hBQ : B⊆Q) (hCQ : C⊆Q)
    (hno : ∀ q∈A, q∈B → q∉C)
    (hA : (A∩(B∪C)).card≤2)
    (hB : (B∩(A∪C)).card≤2)
    (hC : (C∩(A∪B)).card≤2) :
    (A∩B).card=1 ∧ (A∩C).card=1 ∧ (B∩C).card=1 := by
  have h1 := overlap_budget A B C (overlap_disjoint A B C hno)
  have h2 := overlap_budget B A C (overlap_disjoint B A C (fun q hB hA => hno q hA hB))
  have h3 := overlap_budget C A B (overlap_disjoint C A B (fun q hC hA hB => hno q hA hB hC))
  rw [inter_comm B A] at h2
  rw [inter_comm C A,inter_comm C B] at h3
  have hAB := card_union_add_card_inter A B
  have hABC := card_union_add_card_inter (A∪B) C
  have hU := card_le_card (union_subset (union_subset hAQ hBQ) hCQ)
  rw [inter_comm (A∪B) C,← h3] at hABC
  omega

/-- Once the quartic triangle is known, the five-row meets each quartic
in at most two columns, since no column has three owners. -/
theorem triangle_five_pair (A B C D : Finset V)
    (ha : A.card=4) (hd : D.card=5)
    (hab : (A∩B).card=1) (hac : (A∩C).card=1)
    (hno : ∀ q∈A, q∈B → q∉C)
    (hD : ∀ q∈A, q∈B∪C → q∉D) :
    7≤(A∪D).card := by
  have h1 := overlap_budget A B C (overlap_disjoint A B C hno)
  have h2 := overlap_budget A (B∪C) D (overlap_disjoint A (B∪C) D hD)
  have h3 := card_le_card (inter_subset_left : A∩((B∪C)∪D)⊆A)
  have h4 := card_union_add_card_inter A D
  omega

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.two_quartic_pair_geometry
#print axioms Main7A2.CrossGroupMixed.three_quartic_overlap_triangle
#print axioms Main7A2.CrossGroupMixed.triangle_five_pair
