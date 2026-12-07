import Main7A2.AdjacentProtectedSwap

open Main7 Finset

namespace Main7A2

variable {k : ℕ}

def PathCross (A : Finset (Fin k)) (c d : Fin k) : Prop :=
  (c ∈ A ∧ d ∉ A) ∨ (c ∉ A ∧ d ∈ A)

structure PathOrbit (A : Finset (Fin k)) (p : Fin k)
    (Q : Fin k → Fin k → Fin k → Prop) : Prop where
  proper : ∀ {e f g}, Q e f g → e ≠ p ∧ e ≠ f ∧ f ≠ g
  no_alternating : ∀ {e f g}, Q e f g → e ∈ A → f = p → g ≠ e → False
  move_first : ∀ {e f g d}, Q e f g → d ≠ f → d ≠ g → PathCross A f d →
    ∃ e', Q e' d g ∧ (e ≠ f → e ≠ d → e' = e) ∧ (e = d → e' = f)
  move_other : ∀ {e f g d}, Q e f g → d ≠ f → d ≠ g → PathCross A g d →
    ∃ e', Q e' f d ∧ (e ≠ g → e ≠ d → e' = e) ∧
      (e = g → e ∈ A → d = p → e' = e)

namespace PathOrbit

variable {A : Finset (Fin k)} {p : Fin k} {Q : Fin k → Fin k → Fin k → Prop}
variable (O : PathOrbit A p Q)

private theorem spare (A : Finset (Fin k)) (hA : A.card = 2) (hk : 5 ≤ k)
    (p f : Fin k) : ∃ s, s ∉ A ∧ s ≠ p ∧ s ≠ f := by
  classical
  let S := A ∪ ({p,f} : Finset (Fin k))
  have hpair : ({p,f} : Finset (Fin k)).card ≤ 2 := by
    calc
      _ ≤ ({f} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hlt : S.card < (univ : Finset (Fin k)).card := by
    have h := Finset.card_union_le A ({p,f} : Finset (Fin k))
    simp only [Finset.card_univ, Fintype.card_fin]
    change (A ∪ {p,f}).card < k
    omega
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨s,fun h => hs (Finset.mem_union_left _ h),
    fun h => hs (Finset.mem_union_right _ (by simp [h])),
    fun h => hs (Finset.mem_union_right _ (by simp [h]))⟩

private theorem other_A (A : Finset (Fin k)) (hA : A.card = 2)
    (g : Fin k) : ∃ h ∈ A, h ≠ g := by
  classical
  obtain ⟨h,hh,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({g} : Finset (Fin k)).card < A.card by simp [hA])
  exact ⟨h,hh,by simpa using hn⟩

private theorem exact_two (A : Finset (Fin k)) (hA : A.card = 2)
    {e h : Fin k} (he : e ∈ A) (hh : h ∈ A) (hne : e ≠ h) :
    ∀ c, c ∈ A ↔ c = e ∨ c = h := by
  classical
  have hsub : ({e,h} : Finset (Fin k)) ⊆ A := by
    intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact he
    · exact hh
  have heq : ({e,h} : Finset (Fin k)) = A :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hA,hne])
  intro c
  rw [← heq]
  simp

include O

private theorem move_first_fixed {e f g d : Fin k}
    (st : Q e f g) (hd₁ : d ≠ f) (hd₂ : d ≠ g) (cross : PathCross A f d)
    (hed : e ≠ d) : Q e d g := by
  obtain ⟨e',h',he,_⟩ := O.move_first st hd₁ hd₂ cross
  rw [he (O.proper st).2.1 hed] at h'
  exact h'

private theorem move_other_fixed {e f g d : Fin k}
    (st : Q e f g) (hd₁ : d ≠ f) (hd₂ : d ≠ g) (cross : PathCross A g d)
    (heg : e ≠ g) (hed : e ≠ d) : Q e f d := by
  obtain ⟨e',h',he,_⟩ := O.move_other st hd₁ hd₂ cross
  rw [he heg hed] at h'
  exact h'

private theorem finish_A {e f g h : Fin k}
    (hp : p ∉ A) (he : e ∈ A) (hh : h ∈ A) (heh : e ≠ h)
    (st : Q e f g) (hgA : g ∉ A) (hgp : g ≠ p) : False := by
  have hge : g ≠ e := fun eq => hgA (eq.symm ▸ he)
  by_cases hfp : f = p
  · exact O.no_alternating st he hfp hge
  have hpg : p ≠ g := hgp.symm
  by_cases hfA : f ∈ A
  · have st' := O.move_first_fixed st (Ne.symm hfp) hpg
      (Or.inl ⟨hfA,hp⟩) (O.proper st).1
    exact O.no_alternating st' he rfl hge
  · have hfh : h ≠ f := fun eq => hfA (eq ▸ hh)
    have hgh : h ≠ g := fun eq => hgA (eq ▸ hh)
    have st' := O.move_first_fixed st hfh hgh (Or.inr ⟨hfA,hh⟩) heh
    have hph : p ≠ h := fun eq => hp (eq.symm ▸ hh)
    have st'' := O.move_first_fixed st' hph hpg (Or.inl ⟨hh,hp⟩) (O.proper st).1
    exact O.no_alternating st'' he rfl hge

theorem middle_A_not_missing (hA : A.card = 2) (hk : 5 ≤ k) (hp : p ∉ A)
    {e f g : Fin k} (st : Q e f g) (he : e ∈ A) (heg : e ≠ g) : False := by
  classical
  obtain ⟨h,hh,hhe⟩ := other_A A hA e
  have heh : e ≠ h := hhe.symm
  have exactA := exact_two A hA he hh heh
  have hep := (O.proper st).1
  have hpA : p ≠ h := fun eq => hp (eq.symm ▸ hh)
  have clear_p {u : Fin k} (st₁ : Q e u p) (huh : u ≠ h) : False := by
    have st₂ := O.move_other_fixed st₁ huh.symm hpA.symm
      (Or.inr ⟨hp,hh⟩) hep heh
    obtain ⟨s,hsA,hsp,hsu⟩ := spare A hA hk p u
    have hsh : s ≠ h := fun eq => hsA (eq.symm ▸ hh)
    have hes : e ≠ s := fun eq => hsA (eq ▸ he)
    have st₃ := O.move_other_fixed st₂ hsu hsh (Or.inl ⟨hh,hsA⟩) heh hes
    exact O.finish_A hp he hh heh st₃ hsA hsp
  by_cases hgp : g = p
  · subst g
    by_cases hfh : f = h
    · subst f
      obtain ⟨s,hsA,hsp,_⟩ := spare A hA hk p p
      have hsh : s ≠ h := fun eq => hsA (eq.symm ▸ hh)
      have hes : e ≠ s := fun eq => hsA (eq ▸ he)
      have st' := O.move_first_fixed st hsh hsp (Or.inl ⟨hh,hsA⟩) hes
      exact clear_p st' hsh
    · exact clear_p st hfh
  · by_cases hgh : g = h
    · subst g
      obtain ⟨s,hsA,hsp,hsf⟩ := spare A hA hk p f
      have hsh : s ≠ h := fun eq => hsA (eq.symm ▸ hh)
      have hes : e ≠ s := fun eq => hsA (eq ▸ he)
      have st' := O.move_other_fixed st hsf hsh (Or.inl ⟨hh,hsA⟩) heh hes
      exact O.finish_A hp he hh heh st' hsA hsp
    · have hgA : g ∉ A := by
        intro hg
        rcases (exactA g).1 hg with h' | h'
        · exact heg h'.symm
        · exact hgh h'
      exact O.finish_A hp he hh heh st hgA hgp

theorem middle_equals_other (hA : A.card = 2) (hk : 5 ≤ k) (hp : p ∉ A)
    {e f g : Fin k} (st : Q e f g) : e = g := by
  classical
  by_contra heg
  by_cases heA : e ∈ A
  · exact O.middle_A_not_missing hA hk hp st heA heg
  · have reduce {u : Fin k} (st₁ : Q e u g) (hu : u ∈ A) : False := by
      obtain ⟨e',st₂,_,he'⟩ := O.move_first st₁ (O.proper st₁).2.1 heg
        (Or.inl ⟨hu,heA⟩)
      rw [he' rfl] at st₂
      exact O.middle_A_not_missing hA hk hp st₂ hu (O.proper st₁).2.2
    by_cases hfA : f ∈ A
    · exact reduce st hfA
    · obtain ⟨h,hh,hg⟩ := other_A A hA g
      have hne : h ≠ f := fun eq => hfA (eq ▸ hh)
      have heh : e ≠ h := fun eq => heA (eq.symm ▸ hh)
      have st' := O.move_first_fixed st hne hg (Or.inr ⟨hfA,hh⟩) heh
      exact reduce st' hh

theorem first_equals_firstleg (hA : A.card = 2) (hk : 5 ≤ k) (hp : p ∉ A)
    {e f g : Fin k} (st : Q e f g) : p = f := by
  classical
  have heg := O.middle_equals_other hA hk hp st
  subst g
  by_contra hpf
  have reduce {h : Fin k} (st₁ : Q h f h) (hh : h ∈ A) : False := by
    have hph : p ≠ h := fun eq => hp (eq.symm ▸ hh)
    obtain ⟨e',st₂,_,he'⟩ := O.move_other st₁ hpf hph (Or.inl ⟨hh,hp⟩)
    rw [he' rfl hh rfl] at st₂
    exact hph ((O.middle_equals_other hA hk hp st₂).symm)
  by_cases heA : e ∈ A
  · exact reduce st heA
  · obtain ⟨h,hh,hf⟩ := other_A A hA f
    have hhe : h ≠ e := fun eq => heA (eq ▸ hh)
    obtain ⟨e',st',_,_⟩ := O.move_other st hf hhe (Or.inr ⟨heA,hh⟩)
    have heh := O.middle_equals_other hA hk hp st'
    rw [heh] at st'
    exact reduce st' hh

theorem impossible (hA : A.card = 2) (hk : 5 ≤ k) (hp : p ∉ A)
    {e f g : Fin k} (st : Q e f g) : False := by
  classical
  have hpf := O.first_equals_firstleg hA hk hp st
  subst f
  obtain ⟨h,hh,hg⟩ := other_A A hA g
  have hhp : h ≠ p := fun eq => hp (eq ▸ hh)
  obtain ⟨e',st',_,_⟩ := O.move_first st hhp hg (Or.inr ⟨hp,hh⟩)
  exact hhp ((O.first_equals_firstleg hA hk hp st').symm)

end PathOrbit
end Main7A2
