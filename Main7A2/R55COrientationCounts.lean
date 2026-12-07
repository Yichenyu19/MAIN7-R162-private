import Main7.HallTransfer
import Mathlib.Combinatorics.Enumerative.DoubleCounting

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.RowOrientation
variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

def used (L : I → Finset C) : Finset C := (univ : Finset I).biUnion L
def occurs (L : I → Finset C) (c : C) : Finset I := univ.filter (fun i => c ∈ L i)
def singletons (L : I → Finset C) : Finset C := (used L).filter (fun c => (occurs L c).card = 1)

theorem row_hall (L : I → Finset C) (hrow : ∀ i, (L i).card = 2)
    (hfreq : ∀ c, (occurs L c).card ≤ 2) (X : Finset I) :
    X.card ≤ (X.biUnion L).card := by
  classical
  have h : X.card * 2 ≤ (X.biUnion L).card * 2 := by
    apply card_mul_le_card_mul (fun i c => c ∈ L i)
    · intro i hi
      have he : (X.biUnion L).bipartiteAbove (fun i c => c ∈ L i) i = L i := by
        ext c
        simp only [mem_bipartiteAbove]
        exact ⟨And.right,fun hc => ⟨mem_biUnion.mpr ⟨i,hi,hc⟩,hc⟩⟩
      rw [he,hrow]
    · intro c _
      apply le_trans _ (hfreq c)
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_bipartiteBelow _).mp hi |>.2⟩
  omega

/-- Adding every singly used colour to a set of row neighbours
leaves at most one unselected double colour per omitted row.
This is the Hall bound for padding rows with single-use colours. -/
theorem padded_hall (L : I → Finset C) (hrow : ∀ i, (L i).card = 2)
    (hfreq : ∀ c, (occurs L c).card ≤ 2) (X : Finset I) :
    X.card + ((used L).card - Fintype.card I) ≤
      (X.biUnion L ∪ singletons L).card := by
  classical
  let N := X.biUnion L ∪ singletons L
  let T := used L \ N
  let O := (univ : Finset I) \ X
  have hN : N ⊆ used L := by
    apply union_subset
    · intro c hc
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
    · exact filter_subset _ _
  have hT : T.card * 2 ≤ O.card * 2 := by
    apply card_mul_le_card_mul' (fun i c => c ∈ L i)
    · intro c hc
      have hm : c ∈ used L := (mem_sdiff.mp hc).1
      have hn : c ∉ N := (mem_sdiff.mp hc).2
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
      have hp : 0 < (occurs L c).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have hne : (occurs L c).card ≠ 1 := fun h =>
        hn (mem_union_right _ (mem_filter.mpr ⟨hm,h⟩))
      have he : O.bipartiteBelow (fun i c => c ∈ L i) c = occurs L c := by
        ext i
        simp only [mem_bipartiteBelow,occurs,mem_filter,mem_univ,true_and,O,mem_sdiff]
        constructor
        · exact And.right
        · intro hi
          exact ⟨fun hix => hn (mem_union_left _ (mem_biUnion.mpr ⟨i,hix,hi⟩)),hi⟩
      rw [he]
      omega
    · intro i _
      have h := card_le_card (show T.bipartiteAbove (fun i c => c ∈ L i) i ⊆ L i from
        fun c hc => (mem_bipartiteAbove _).mp hc |>.2)
      rw [hrow] at h
      exact h
  have hTcard := card_sdiff_add_card_eq_card hN
  have hOcard := card_sdiff_add_card_eq_card (subset_univ X)
  rw [card_univ] at hOcard
  have hU := row_hall L hrow hfreq (univ : Finset I)
  change Fintype.card I ≤ (used L).card at hU
  change X.card + ((used L).card - Fintype.card I) ≤ N.card
  change T.card + N.card = (used L).card at hTcard
  change O.card + X.card = Fintype.card I at hOcard
  omega

end Main7A2.RowOrientation
#print axioms Main7A2.RowOrientation.row_hall
#print axioms Main7A2.RowOrientation.padded_hall
