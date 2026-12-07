import Main7A2.R29CForkOrbitModel

namespace Main7A2.ForkOrbit

/-- Restricted-growth words: a new colour may use at most the next label. -/
def BoundedWord (m : Nat) : List C → Prop
  | [] => True
  | a :: L => a.val ≤ m ∧ BoundedWord (max m (a.val+1)) L
instance (m : Nat) (L : List C) : Decidable (BoundedWord m L) := by
  induction L generalizing m with
  | nil => exact isTrue trivial
  | cons a L ih =>
    unfold BoundedWord
    letI := ih (max m (a.val+1))
    infer_instance

theorem normalize_one (m : Nat) (a : C) :
    ∃ p : Equiv.Perm C, (∀ c : C, c.val < m → p c = c) ∧ (p a).val ≤ m := by
  by_cases ha : a.val ≤ m
  · exact ⟨Equiv.refl C,fun _ _ => rfl,ha⟩
  have hm : m < 7 := lt_trans (lt_of_not_ge ha) a.isLt
  let b : C := ⟨m,hm⟩
  refine ⟨Equiv.swap a b,?_,?_⟩
  · intro c hc
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have he := congrArg Fin.val h
      omega
    · intro h
      have he : c.val = m := congrArg Fin.val h
      omega
  · rw [Equiv.swap_apply_left]

/-- Every word of colours admits an honest global permutation to a
restricted-growth word; the previously used labels are fixed. -/
theorem normalize_word (L : List C) (m : Nat) :
    ∃ p : Equiv.Perm C, (∀ c : C, c.val < m → p c = c) ∧
      BoundedWord m (L.map p) := by
  cases L with
  | nil => exact ⟨Equiv.refl C,fun _ _ => rfl,trivial⟩
  | cons a L =>
    obtain ⟨p,hp,ha⟩ := normalize_one m a
    let n := max m ((p a).val+1)
    obtain ⟨q,hq,hL⟩ := normalize_word (L.map p) n
    have hpa : q (p a) = p a := hq _ (by dsimp [n]; omega)
    refine ⟨p.trans q,?_,?_⟩
    · intro c hc
      change q (p c) = c
      rw [hp c hc,hq c (lt_of_lt_of_le hc (le_max_left _ _))]
    · change (q (p a)).val ≤ m ∧
        BoundedWord (max m ((q (p a)).val+1)) (L.map (p.trans q))
      rw [hpa]
      constructor
      · exact ha
      · change BoundedWord n (L.map (fun c => q (p c)))
        have hm : (L.map p).map q = L.map (fun c => q (p c)) := List.map_map
        exact hm ▸ hL
termination_by L.length
decreasing_by simp

def State.word (S : State) : List C := [S.b,S.a,S.d,S.e,S.p,S.q,S.h,S.j]

def State.Canonical (S : State) : Prop := BoundedWord 0 S.word
instance (S : State) : Decidable S.Canonical := by unfold State.Canonical; infer_instance

theorem canonical_rename (S : State) :
    ∃ p : Equiv.Perm C, (S.rename p).Canonical := by
  obtain ⟨p,_,h⟩ := normalize_word S.word 0
  exact ⟨p,h⟩

theorem canonical_head (S : State) (hc : S.Canonical) (hv : S.Valid) :
    S.b = 0 ∧ S.a = 1 ∧
      ((S.d = 0 ∧ S.e = 2) ∨ (S.d = 2 ∧ (S.e = 0 ∨ S.e = 3))) := by
  have H := hc
  change S.b.val ≤ 0 ∧ S.a.val ≤ max 0 (S.b.val+1) ∧ _ at H
  have hb : S.b = 0 := Fin.ext (by omega)
  have hab : S.a.val ≠ 0 := by
    intro h
    exact hv.1 (hb.trans (Fin.ext h).symm)
  have ha : S.a = 1 := Fin.ext (by have hh := H.2.1; rw [hb] at hh; norm_num at hh; omega)
  have hd : S.d.val ≤ 2 := by
    have hh := H.2.2
    change S.d.val ≤ max (max 0 (S.b.val+1)) (S.a.val+1) ∧ _ at hh
    rw [hb,ha] at hh
    exact hh.1
  have hda : S.d.val ≠ 1 := by
    intro h
    exact hv.2.1 (ha.trans (Fin.ext h).symm)
  have he : S.e.val ≤ max 2 (S.d.val+1) := by
    have hh := H.2.2.2
    change S.e.val ≤ max (max (max 0 (S.b.val+1)) (S.a.val+1)) (S.d.val+1) ∧ _ at hh
    rw [hb,ha] at hh
    exact hh.1
  have hea : S.e.val ≠ 1 := by
    intro h
    exact hv.2.2.1 (ha.trans (Fin.ext h).symm)
  have hde : S.d.val ≠ S.e.val := fun h => hv.2.2.2.1 (Fin.ext h)
  refine ⟨hb,ha,?_⟩
  by_cases hd0 : S.d.val = 0
  · have hd' : S.d = 0 := Fin.ext hd0
    exact Or.inl ⟨hd',Fin.ext (by omega)⟩
  · have hd2 : S.d.val = 2 := by omega
    exact Or.inr ⟨Fin.ext hd2,by
      by_cases he0 : S.e.val = 0
      · exact Or.inl (Fin.ext he0)
      · exact Or.inr (Fin.ext (by omega))⟩

end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.normalize_word
#print axioms Main7A2.ForkOrbit.canonical_rename
#print axioms Main7A2.ForkOrbit.canonical_head
