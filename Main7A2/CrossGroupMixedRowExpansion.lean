import Main7A2.CrossGroupMixedShoreMinDegree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Incidence conservation with one unused slot. Every column is occupied,
and at most one column can be missed by a set omitting at most one owner. -/
theorem full_high_column_budget (Q : Finset V) (N : W → Finset V)
    (hsub : ∀ a, N a ⊆ Q)
    (hcap : ∀ q∈Q, (univ.filter (fun a : W => q∈N a)).card≤2)
    (hsum : 2*Q.card≤(∑ a : W, (N a).card)+1)
    (X : Finset W) :
    (X=univ → X.biUnion N=Q) ∧
    (Fintype.card W≤X.card+1 → Q.card≤(X.biUnion N).card+1) := by
  classical
  let U := X.biUnion N
  let B := Q \ U
  have hU : U⊆Q := by
    intro q hq
    obtain ⟨a,ha,hqa⟩ := mem_biUnion.mp hq
    exact hsub a hqa
  have hcount :
      (∑ a : W, (N a).card) =
        ∑ q∈Q, (univ.filter (fun a : W => q∈N a)).card := by
    calc
      _ = ∑ a : W, ∑ q∈Q, if q∈N a then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter]
        have he : Q.filter (fun q => q∈N a)=N a := by
          ext q
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨hsub a h,h⟩⟩
        rw [he]
        simp
      _ = ∑ q∈Q, ∑ a : W, if q∈N a then (1:ℕ) else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        rw [← sum_filter]
        simp
  have hBcard := card_sdiff_add_card_eq_card hU
  have hsplit :
      (∑ q∈Q, (univ.filter (fun a : W => q∈N a)).card) =
        (∑ q∈U, (univ.filter (fun a : W => q∈N a)).card) +
        (∑ q∈B, (univ.filter (fun a : W => q∈N a)).card) := by
    have he : U∪B=Q := by
      ext q
      simp only [B,mem_union,mem_sdiff]
      exact ⟨fun h => h.elim (fun hu => hU hu) And.left,fun h => by
        by_cases hu : q∈U
        · exact Or.inl hu
        · exact Or.inr ⟨h,hu⟩⟩
    have hd : Disjoint U B := disjoint_left.mpr (fun q hq hb => (mem_sdiff.mp hb).2 hq)
    rw [← he,sum_union hd]
  have hUcap :
      (∑ q∈U, (univ.filter (fun a : W => q∈N a)).card)≤2*U.card := by
    calc
      _ ≤ ∑ _q∈U,(2:ℕ) := sum_le_sum (fun q hq => hcap q (hU hq))
      _ = _ := by simp [mul_comm]
  have hmiss (q : V) (hq : q∈B) :
      (univ.filter (fun a : W => q∈N a))⊆univ \ X := by
    intro a ha
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hx
    exact (mem_sdiff.mp hq).2 (mem_biUnion.mpr ⟨a,hx,(mem_filter.mp ha).2⟩)
  have hbound (m : ℕ) (hm : (univ \ X).card≤m) :
      (∑ q∈B, (univ.filter (fun a : W => q∈N a)).card)≤m*B.card := by
    calc
      _ ≤ ∑ _q∈B,m := sum_le_sum (fun q hq => (card_le_card (hmiss q hq)).trans hm)
      _ = _ := by simp [mul_comm]
  constructor
  · intro hX
    have h0 : (univ \ X).card≤0 := by simp [hX]
    have hb := hbound 0 h0
    have hs := hsum
    rw [hcount,hsplit] at hs
    change B.card+U.card=Q.card at hBcard
    have he : B.card=0 := by omega
    have hcard : Q.card≤U.card := by omega
    exact eq_of_subset_of_card_le hU hcard
  · intro hX
    have h0 : (univ \ X).card≤1 := by
      have hh := card_sdiff_add_card_eq_card (subset_univ X)
      rw [card_univ] at hh
      omega
    have hb := hbound 1 h0
    have hs := hsum
    rw [hcount,hsplit] at hs
    change B.card+U.card=Q.card at hBcard
    change Q.card≤U.card+1
    omega

/-- R92's full-high Hall expansion after deleting at most one full row.
Only the pair-union bound needs local quartic geometry. -/
theorem full_high_expansion (Q Q' : Finset V) (N : W → Finset V)
    (k : ℕ) (hk : k=2 ∨ k=3)
    (hW : Fintype.card W=k+1) (hQ : Q.card=2*k+3)
    (hQ' : Q'⊆Q) (hsize : Q'.card=k+5)
    (hsub : ∀ a, N a⊆Q) (hmin : ∀ a, 4≤(N a).card)
    (hcap : ∀ q∈Q, (univ.filter (fun a : W => q∈N a)).card≤2)
    (hsum : 2*Q.card≤(∑ a : W,(N a).card)+1)
    (hpair : ∀ a b : W, a≠b → k+4≤(N a∪N b).card) :
    (∀ a, 3≤(N a∩Q').card) ∧
    (∀ X : Finset W, 2≤X.card → X.card+4≤(X.biUnion (fun a => N a∩Q')).card) := by
  classical
  have hd := card_sdiff_add_card_eq_card hQ'
  have hremove (S : Finset V) (hS : S⊆Q) :
      S.card≤(S∩Q').card+(k-2) := by
    have hs : S\Q'⊆Q\Q' := by
      intro q hq
      exact mem_sdiff.mpr ⟨hS (mem_sdiff.mp hq).1,(mem_sdiff.mp hq).2⟩
    have hh := card_le_card hs
    have hi : (S\Q').card+(S∩Q').card=S.card := by
      have he : S\(S∩Q')=S\Q' := by
        ext q
        simp only [mem_sdiff,mem_inter]
        tauto
      have h := card_sdiff_add_card_eq_card (inter_subset_left : S∩Q'⊆S)
      rw [he] at h
      exact h
    rcases hk with h|h <;> omega
  constructor
  · intro a
    have h := hremove (N a) (hsub a)
    have hm := hmin a
    rcases hk with h'|h' <;> omega
  · intro X hX
    let U := X.biUnion N
    have hU : U⊆Q := by
      intro q hq
      obtain ⟨a,ha,hqa⟩ := mem_biUnion.mp hq
      exact hsub a hqa
    have hI : X.biUnion (fun a => N a∩Q')=U∩Q' := by
      ext q
      simp only [U,mem_biUnion,mem_inter]
      constructor
      · rintro ⟨a,ha,hqa,hq⟩
        exact ⟨⟨a,ha,hqa⟩,hq⟩
      · rintro ⟨⟨a,ha,hqa⟩,hq⟩
        exact ⟨a,ha,hqa,hq⟩
    rw [hI]
    have hrem := hremove U hU
    have hXmax := card_le_univ X
    rw [hW] at hXmax
    by_cases h2 : X.card=2
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0<X.card by omega)
      obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a}:Finset W).card<X.card by simp [h2])
      have hab : a≠b := fun h => hba (mem_singleton.mpr h.symm)
      have hsub' : N a∪N b⊆U := by
        intro q hq
        rcases mem_union.mp hq with hq|hq
        · exact mem_biUnion.mpr ⟨a,ha,hq⟩
        · exact mem_biUnion.mpr ⟨b,hb,hq⟩
      have hp := (hpair a b hab).trans (card_le_card hsub')
      rcases hk with h|h <;> omega
    · have hc := full_high_column_budget Q N hsub hcap hsum X
      by_cases he : X=univ
      · have hu := hc.1 he
        change U=Q at hu
        rw [hu]
        have hi : Q∩Q'=Q' := inter_eq_right.mpr hQ'
        rw [hi]
        omega
      · have hstrict : X.card<Fintype.card W := by
          rw [← card_univ]
          exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,he⟩)
        have hc' := hc.2 (by omega)
        change Q.card≤U.card+1 at hc'
        rcases hk with h|h <;> omega
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.full_high_column_budget
#print axioms Main7A2.CrossGroupMixed.full_high_expansion
