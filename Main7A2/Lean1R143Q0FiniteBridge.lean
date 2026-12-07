import Main7A2.Lean1R143ThreeOwnerBudgetComplete
import Main7A2.Lean1R143ThreeOwnerFiniteSets

open Finset
set_option maxHeartbeats 3000000
namespace Main7A2.Lean1R143.ThreeOwnerArithmetic
variable {V : Type*} [DecidableEq V]

/-- The physical finite-set bridge is independent of graph
elaboration and of the particular implementations of Row. -/
theorem q0_finite_bridge (A B C : Row 0)
    (X Y Z U W T P M H : Finset V) (L N g clean : ℕ)
    (sa : A.six = U.card) (sb : B.six = W.card) (sc : C.six = T.card)
    (pa : A.priv = (X ∩ P).card) (pb : B.priv = (Y ∩ P).card) (pc : C.priv = (Z ∩ P).card)
    (da : A.dbl = X.card - A.priv) (db : B.dbl = Y.card - B.priv) (dc : C.dbl = Z.card - C.priv)
    (hPM : Disjoint P M)
    (hSingle : ∀ w, w ∈ P ∪ M ↔ SingleRegion X Y Z w)
    (hNoTriple : ∀ w ∈ X, w ∈ Y → w ∈ Z → False)
    (strongA : U.card = 2 → (X ∩ M).card ≤ 1)
    (strongB : W.card = 2 → (Y ∩ M).card ≤ 1)
    (strongC : T.card = 2 → (Z ∩ M).card ≤ 1)
    (capAB : 0 < U.card ∨ 0 < W.card → (X ∩ Y).card ≤ 2)
    (capAC : 0 < U.card ∨ 0 < T.card → (X ∩ Z).card ≤ 2)
    (capBC : 0 < W.card ∨ 0 < T.card → (Y ∩ Z).card ≤ 2)
    (strAB : 2 ≤ U.card ∨ 2 ≤ W.card → (X ∩ Y).card ≤ 1)
    (strAC : 2 ≤ U.card ∨ 2 ≤ T.card → (X ∩ Z).card ≤ 1)
    (strBC : 2 ≤ W.card ∨ 2 ≤ T.card → (Y ∩ Z).card ≤ 1)
    (disAB : (2 ≤ U.card ∨ 2 ≤ W.card) → 0 < (X ∩ Y).card → Disjoint U W)
    (disAC : (2 ≤ U.card ∨ 2 ≤ T.card) → 0 < (X ∩ Z).card → Disjoint U T)
    (disBC : (2 ≤ W.card ∨ 2 ≤ T.card) → 0 < (Y ∩ Z).card → Disjoint W T)
    (hH : H = U ∪ W ∪ T)
    (hmark : 3*H.card ≤ U.card+W.card+T.card+2*L+M.card+2*N+g)
    (hg0 : P.card = 0 → g = 0)
    (hg1 : N=0 → P.card=1 → g=0)
    (hexcess : A.score+B.score+C.score+6*(clean:ℤ)+3*(N:ℤ)=12)
    (hslack : 3*((L:ℤ)+M.card)+9=2*(A.score+B.score+C.score)+15*(clean:ℤ))
    (hpar : Even (N+M.card)) (hnot : N+M.card ≠ 2) : False := by
  obtain ⟨hRA,hRB,hRC,hP,hM⟩ := three_support_counts X Y Z P M hPM hSingle hNoTriple
  have hPsum : P.card = A.priv+B.priv+C.priv := by rw [pa,pb,pc]; exact hP
  have hsubU : U ⊆ H := by rw [hH]; exact fun w hw => mem_union_left _ (mem_union_left _ hw)
  have hsubW : W ⊆ H := by rw [hH]; exact fun w hw => mem_union_left _ (mem_union_right _ hw)
  have hsubT : T ⊆ H := by rw [hH]; exact fun w hw => mem_union_right _ hw
  have markPair (R S : Finset V) (hd : Disjoint R S) (hr : R ⊆ H) (hs : S ⊆ H) :
      R.card+S.card ≤ H.card := by
    rw [← card_union_of_disjoint hd]
    exact card_le_card (union_subset hr hs)
  have rowArith (f p m i j : ℕ) (hf : f = p+m+i+j) : i+j+m = f-p := by omega
  have hrowA : (X ∩ Y).card+(X ∩ Z).card+(X ∩ M).card = A.dbl := by
    rw [da,pa]
    exact rowArith _ _ _ _ _ hRA
  have hrowB : (X ∩ Y).card+(Y ∩ Z).card+(Y ∩ M).card = B.dbl := by
    rw [db,pb]
    exact rowArith _ _ _ _ _ hRB
  have hrowC : (X ∩ Z).card+(Y ∩ Z).card+(Z ∩ M).card = C.dbl := by
    rw [dc,pc]
    exact rowArith _ _ _ _ _ hRC
  have disAB' (hh : A.six=2 ∨ B.six=2) (hp : 0 < (X ∩ Y).card) : Disjoint U W := by
    rw [sa,sb] at hh
    exact disAB (hh.imp (fun h => by omega) (fun h => by omega)) hp
  have disAC' (hh : A.six=2 ∨ C.six=2) (hp : 0 < (X ∩ Z).card) : Disjoint U T := by
    rw [sa,sc] at hh
    exact disAC (hh.imp (fun h => by omega) (fun h => by omega)) hp
  have disBC' (hh : B.six=2 ∨ C.six=2) (hp : 0 < (Y ∩ Z).card) : Disjoint W T := by
    rw [sb,sc] at hh
    exact disBC (hh.imp (fun h => by omega) (fun h => by omega)) hp
  have markArith (h u w t l m n g : ℕ)
      (hh : 3*h ≤ u+w+t+2*l+m+2*n+g) : 3*h ≤ u+w+t+2*l+m+2*n+3*g := by omega
  let I : Incidence A B C :=
    { ab := (X ∩ Y).card
      ac := (X ∩ Z).card
      bc := (Y ∩ Z).card
      ma := (X ∩ M).card
      mb := (Y ∩ M).card
      mc := (Z ∩ M).card
      h := H.card
      g := g
      N := N
      L := L
      rowA := hrowA
      rowB := hrowB
      rowC := hrowC
      strongA := fun h _ => strongA (sa ▸ h)
      strongB := fun h _ => strongB (sb ▸ h)
      strongC := fun h _ => strongC (sc ▸ h)
      capAB := by rw [sa,sb]; simpa only [Nat.add_zero] using capAB
      capAC := by rw [sa,sc]; simpa only [Nat.add_zero] using capAC
      capBC := by rw [sb,sc]; simpa only [Nat.add_zero] using capBC
      doubleAB := fun h _ => by
        simpa only [Nat.add_zero] using strAB (Or.inl (le_of_eq (sa ▸ h).symm))
      doubleAC := fun h _ => by
        simpa only [Nat.add_zero] using strAC (Or.inl (le_of_eq (sa ▸ h).symm))
      doubleBC := fun h _ => by
        simpa only [Nat.add_zero] using strBC (Or.inl (le_of_eq (sb ▸ h).symm))
      disjointAB := fun h hp => by
        rw [Nat.add_zero] at hp
        rw [sa,sb]
        exact markPair U W (disAB' h hp) hsubU hsubW
      disjointAC := fun h hp => by
        rw [Nat.add_zero] at hp
        rw [sa,sc]
        exact markPair U T (disAC' h hp) hsubU hsubT
      disjointBC := fun h hp => by
        rw [Nat.add_zero] at hp
        rw [sb,sc]
        exact markPair W T (disBC' h hp) hsubW hsubT
      disjointAll := fun hab hpab hac hpac hbc hpbc => by
        simp only [Nat.add_zero] at hpab hpac hpbc
        have hh := three_disjoint_row_count U W T (disAB' hab hpab)
          (disAC' hac hpac) (disBC' hbc hpbc)
        rw [sa,sb,sc,hH]
        exact le_of_eq hh.symm
      marked_slack := by
        rw [sa,sb,sc]
        have hh := markArith _ _ _ _ _ _ _ _ hmark
        rw [hM] at hh
        -- Only a linear rearrangement of the exact partition identity.
        omega
      no_private_cubic := fun h => hg0 (hPsum.trans h)
      one_private_cubic := fun hn h => hg1 hn (hPsum.trans h) }
  have hmI : I.mixed = M.card := hM.symm
  have SI : StrongPairs I := by
    constructor
    · intro hh
      change (X ∩ Y).card+0 ≤ 1
      rw [Nat.add_zero]
      rw [sa,sb] at hh
      exact strAB (hh.imp (fun h => le_of_eq h.symm) (fun h => le_of_eq h.symm))
    · intro hh
      change (X ∩ Z).card+0 ≤ 1
      rw [Nat.add_zero]
      rw [sa,sc] at hh
      exact strAC (hh.imp (fun h => le_of_eq h.symm) (fun h => le_of_eq h.symm))
    · intro hh
      change (Y ∩ Z).card+0 ≤ 1
      rw [Nat.add_zero]
      rw [sb,sc] at hh
      exact strBC (hh.imp (fun h => le_of_eq h.symm) (fun h => le_of_eq h.symm))
  let Bgt : PhysicalBudget I :=
    { clean := clean
      excess := hexcess
      slack := by rw [hmI]; exact hslack
      parity := by rw [hmI]; exact hpar
      not_two := by rw [hmI]; exact hnot }
  exact q0_strong_budget_impossible A B C I SI Bgt

end Main7A2.Lean1R143.ThreeOwnerArithmetic
#print axioms Main7A2.Lean1R143.ThreeOwnerArithmetic.q0_finite_bridge
