import Main7A2.CollabOneTwoFourCanonicalCore
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates

def sortedR4Fun (t : Fin 3) (f : Fin 3 → Fin 16) : Prop :=
  if t.val=0 then f 0 ≤ f 2 else f 0 ≤ f 1 ∧ f 1 ≤ f 2

def sortedW4Fun (t : Fin 3) (f : Fin 4 → Fin 16) : Prop :=
  if t.val=1 then f 0 ≤ f 1 ∧ f 2 ≤ f 3
  else f 0 ≤ f 1 ∧ f 1 ≤ f 2 ∧ f 2 ≤ f 3

def swapIf3 (f : Fin 3 → Fin 16) (e : Fin 3 ≃ Fin 3) (i j : Fin 3) : Fin 3 ≃ Fin 3 :=
  if f (e i) ≤ f (e j) then e else (Equiv.swap i j).trans e

theorem swapIf3_order (f : Fin 3 → Fin 16) (e : Fin 3 ≃ Fin 3)
    (i j : Fin 3) (hij : i≠j) :
    f (swapIf3 f e i j i) ≤ f (swapIf3 f e i j j) := by
  unfold swapIf3
  split_ifs with h
  · exact h
  · simpa using (le_of_not_ge h)

def swapIf4 (f : Fin 4 → Fin 16) (e : Fin 4 ≃ Fin 4) (i j : Fin 4) : Fin 4 ≃ Fin 4 :=
  if f (e i) ≤ f (e j) then e else (Equiv.swap i j).trans e

theorem swapIf4_order (f : Fin 4 → Fin 16) (e : Fin 4 ≃ Fin 4)
    (i j : Fin 4) (hij : i≠j) :
    f (swapIf4 f e i j i) ≤ f (swapIf4 f e i j j) := by
  unfold swapIf4
  split_ifs with h
  · exact h
  · simpa using (le_of_not_ge h)

theorem swapIf4_fix (f : Fin 4 → Fin 16) (e : Fin 4 ≃ Fin 4)
    (i j k : Fin 4) (hki : k≠i) (hkj : k≠j) :
    swapIf4 f e i j k=e k := by
  unfold swapIf4
  split_ifs
  · rfl
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hki hkj]

def sortedList4 {n : Nat} (f : Fin n → Fin 16) : List (Fin n) :=
  (List.finRange n).mergeSort (fun i j => decide (f i ≤ f j))

theorem sortedList4_pairwise {n : Nat} (f : Fin n → Fin 16) :
    List.Pairwise (fun i j => f i ≤ f j) (sortedList4 f) := by
  have htrans : ∀ a b c, decide (f a ≤ f b)=true → decide (f b ≤ f c)=true →
      decide (f a ≤ f c)=true := by
    intro a b c hab hbc
    exact decide_eq_true (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
  have htotal : ∀ a b, (decide (f a ≤ f b) || decide (f b ≤ f a))=true := by
    intro a b
    rcases le_total (f a) (f b) with h|h <;> simp [h]
  have hp := List.pairwise_mergeSort (le:=fun a b => decide (f a ≤ f b))
    htrans htotal (List.finRange n)
  simpa [sortedList4] using hp

def sortedIndex4 {n : Nat} (f : Fin n → Fin 16) (i : Fin n) : Fin n :=
  (sortedList4 f).get ⟨i.val, by simp [sortedList4]⟩

noncomputable def sortedPerm4 {n : Nat} (f : Fin n → Fin 16) : Fin n ≃ Fin n := by
  classical
  let l := sortedList4 f
  have hlen : l.length=n := by simp [l,sortedList4]
  have hp : l.Perm (List.finRange n) := by
    exact List.mergeSort_perm (List.finRange n) (fun i j => decide (f i ≤ f j))
  have hn : l.Nodup := (List.Perm.nodup_iff hp).2 (List.nodup_finRange n)
  have hinj : Function.Injective (sortedIndex4 f) := by
    intro i j hij
    have hget : l.get ⟨i.val,by omega⟩=l.get ⟨j.val,by omega⟩ := by
      simpa [sortedIndex4,l] using hij
    have hidx := (hn.get_inj_iff).mp hget
    apply Fin.ext
    simpa using congrArg Fin.val hidx
  exact Equiv.ofBijective (sortedIndex4 f)
    ((Fintype.bijective_iff_injective_and_card (sortedIndex4 f)).2 ⟨hinj,by simp⟩)

theorem sortedPerm4_order {n : Nat} (f : Fin n → Fin 16) (i j : Fin n) (hij : i<j) :
    f (sortedPerm4 f i) ≤ f (sortedPerm4 f j) := by
  have hp := sortedList4_pairwise f
  have h := (List.pairwise_iff_get.mp hp)
    ⟨i.val,by simp [sortedList4]⟩ ⟨j.val,by simp [sortedList4]⟩ hij
  change f (sortedIndex4 f i) ≤ f (sortedIndex4 f j)
  simpa [sortedIndex4] using h

noncomputable def sort3Perm4 (f : Fin 3 → Fin 16) : Fin 3 ≃ Fin 3 := sortedPerm4 f
noncomputable def sort4Perm4 (f : Fin 4 → Fin 16) : Fin 4 ≃ Fin 4 := sortedPerm4 f

def sortPairPair4 (f : Fin 4 → Fin 16) : Fin 4 ≃ Fin 4 :=
  let e1 := swapIf4 f (Equiv.refl (Fin 4)) 0 1
  swapIf4 f e1 2 3

noncomputable def sortRPerm4 (t : Fin 3) (f : Fin 3 → Fin 16) : Fin 3 ≃ Fin 3 :=
  if t.val=0 then swapIf3 f (Equiv.refl (Fin 3)) 0 2 else sort3Perm4 f

noncomputable def sortWPerm4 (t : Fin 3) (f : Fin 4 → Fin 16) : Fin 4 ≃ Fin 4 :=
  if t.val=1 then sortPairPair4 f else sort4Perm4 f

theorem sort_R4 (t : Fin 3) (f : Fin 3 → Fin 16) :
    (∀ i j, canonR4 t (sortRPerm4 t f i) (sortRPerm4 t f j)=canonR4 t i j) ∧
      sortedR4Fun t (fun i => f (sortRPerm4 t f i)) := by
  fin_cases t
  · constructor
    · intro i j
      by_cases h : f 0 ≤ f 2
      · simp [canonR4,sortRPerm4,swapIf3,h,Equiv.swap_apply_def]
      · fin_cases i <;> fin_cases j <;> simp [canonR4,sortRPerm4,h,swapIf3,Equiv.swap_apply_def]
    · simpa [sortedR4Fun,sortRPerm4] using
        (swapIf3_order f (Equiv.refl (Fin 3)) 0 2 (by decide))
  · constructor
    · intro i j
      have heq : (sort3Perm4 f i = sort3Perm4 f j) ↔ i=j := by
        constructor
        · intro he
          exact (sort3Perm4 f).injective he
        · rintro rfl
          rfl
      simp [canonR4,sortRPerm4,heq]
    · constructor
      · exact sortedPerm4_order f 0 1 (by decide)
      · exact sortedPerm4_order f 1 2 (by decide)
  · constructor
    · intro i j
      have heq : (sort3Perm4 f i = sort3Perm4 f j) ↔ i=j := by
        constructor
        · intro he
          exact (sort3Perm4 f).injective he
        · rintro rfl
          rfl
      simp [canonR4,sortRPerm4,heq]
    · constructor
      · exact sortedPerm4_order f 0 1 (by decide)
      · exact sortedPerm4_order f 1 2 (by decide)

theorem sort_W4 (t : Fin 3) (f : Fin 4 → Fin 16) :
    (∀ i j, canonW4 t (sortWPerm4 t f i) (sortWPerm4 t f j)=canonW4 t i j) ∧
      sortedW4Fun t (fun i => f (sortWPerm4 t f i)) := by
  fin_cases t
  · constructor
    · intro i j
      have heq : (sort4Perm4 f i = sort4Perm4 f j) ↔ i=j := by
        constructor
        · intro he
          exact (sort4Perm4 f).injective he
        · rintro rfl
          rfl
      simp [canonW4,sortWPerm4,heq]
    · constructor
      · exact sortedPerm4_order f 0 1 (by decide)
      · constructor
        · exact sortedPerm4_order f 1 2 (by decide)
        · exact sortedPerm4_order f 2 3 (by decide)
  · constructor
    · intro i j
      by_cases h01 : f 0 ≤ f 1
      · by_cases h23 : f 2 ≤ f 3
        · fin_cases i <;> fin_cases j <;> simp [canonW4,sortWPerm4,sortPairPair4,swapIf4,h01,h23]
        · fin_cases i <;> fin_cases j <;> simp [canonW4,sortWPerm4,sortPairPair4,swapIf4,h01,h23,Equiv.swap_apply_def]
      · by_cases h23 : f 2 ≤ f 3
        · fin_cases i <;> fin_cases j <;> simp [canonW4,sortWPerm4,sortPairPair4,swapIf4,h01,h23,Equiv.swap_apply_def]
        · fin_cases i <;> fin_cases j <;> simp [canonW4,sortWPerm4,sortPairPair4,swapIf4,h01,h23,Equiv.swap_apply_def]
    ·
      change f (sortPairPair4 f 0) ≤ f (sortPairPair4 f 1) ∧
        f (sortPairPair4 f 2) ≤ f (sortPairPair4 f 3)
      let e1 := swapIf4 f (Equiv.refl (Fin 4)) 0 1
      have h0 : sortPairPair4 f 0=e1 0 := by
        dsimp [sortPairPair4,e1]
        exact swapIf4_fix f (swapIf4 f (Equiv.refl (Fin 4)) 0 1) 2 3 0 (by decide) (by decide)
      have h1 : sortPairPair4 f 1=e1 1 := by
        dsimp [sortPairPair4,e1]
        exact swapIf4_fix f (swapIf4 f (Equiv.refl (Fin 4)) 0 1) 2 3 1 (by decide) (by decide)
      constructor
      · rw [h0,h1]
        exact swapIf4_order f (Equiv.refl (Fin 4)) 0 1 (by decide)
      · exact swapIf4_order f e1 2 3 (by decide)
  · constructor
    · intro i j
      have heq : (sort4Perm4 f i = sort4Perm4 f j) ↔ i=j := by
        constructor
        · intro he
          exact (sort4Perm4 f).injective he
        · rintro rfl
          rfl
      simp [canonW4,sortWPerm4,heq]
    · constructor
      · exact sortedPerm4_order f 0 1 (by decide)
      · constructor
        · exact sortedPerm4_order f 1 2 (by decide)
        · exact sortedPerm4_order f 2 3 (by decide)

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.sortedPerm4
#print axioms Main7A2.Collab.OneTwoCertificates.sort_R4
#print axioms Main7A2.Collab.OneTwoCertificates.sort_W4

