import Main7A2.R55COrientationCounts

open Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.RowOrientation
variable {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]

/-- Orient any finite collection of two-colour rows with colour
frequency at most two. Padding Hall with singly occurring colours
ensures that every doubly occurring colour is selected on both sides. -/
theorem orient_two_rows (L : I → Finset C) (hrow : ∀ i, (L i).card = 2)
    (hfreq : ∀ c, (occurs L c).card ≤ 2) :
    ∃ a b : I → C, Function.Injective a ∧ Function.Injective b ∧
      ∀ i, L i = {a i,b i} ∧ a i ≠ b i := by
  classical
  let U := used L
  let S := singletons L
  let d := U.card - Fintype.card I
  let J := I ⊕ Fin d
  let P : J → Finset C := Sum.elim L (fun _ => S)
  have hU := row_hall L hrow hfreq (univ : Finset I)
  change Fintype.card I ≤ U.card at hU
  have hHall (s : Finset J) : s.card ≤ (s.biUnion P).card := by
    let X : Finset I := univ.filter (fun i => Sum.inl i ∈ s)
    let D : Finset (Fin d) := univ.filter (fun i => Sum.inr i ∈ s)
    let eL : I ↪ J := ⟨Sum.inl,Sum.inl_injective⟩
    let eR : Fin d ↪ J := ⟨Sum.inr,Sum.inr_injective⟩
    have hsplit : s = X.map eL ∪ D.map eR := by
      ext j
      cases j <;> simp [X,D,eL,eR]
    have hdis : Disjoint (X.map eL) (D.map eR) := by
      apply disjoint_left.mpr
      intro j hj hk
      obtain ⟨i,_,rfl⟩ := mem_map.mp hj
      obtain ⟨k,_,he⟩ := mem_map.mp hk
      change Sum.inr k = Sum.inl i at he
      cases he
    have hcard : s.card = X.card + D.card := by
      rw [hsplit,card_union_of_disjoint hdis,card_map,card_map]
    have hD : D.card ≤ d := by
      have h := card_le_card (subset_univ D)
      simpa using h
    have hleft : X.biUnion L ⊆ s.biUnion P := by
      intro c hc
      obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨Sum.inl i,(mem_filter.mp hi).2,hm⟩
    by_cases hd : D.Nonempty
    · obtain ⟨k,hk⟩ := hd
      have hright : S ⊆ s.biUnion P := fun c hc =>
        mem_biUnion.mpr ⟨Sum.inr k,(mem_filter.mp hk).2,hc⟩
      have hcount := padded_hall L hrow hfreq X
      have hsub := card_le_card (union_subset hleft hright)
      change X.card + d ≤ (X.biUnion L ∪ S).card at hcount
      omega
    · have hz : D.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hd)
      have hcount := row_hall L hrow hfreq X
      have hsub := card_le_card hleft
      omega
  obtain ⟨f,hfi,hfm⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp hHall
  have hcardJ : Fintype.card J = U.card := by
    change Fintype.card (I ⊕ Fin d) = U.card
    rw [Fintype.card_sum,Fintype.card_fin]
    dsimp [d]
    omega
  have hsub : (univ : Finset J).image f ⊆ U := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    have hj := hfm j
    cases j with
    | inl i => exact mem_biUnion.mpr ⟨i,mem_univ _,hj⟩
    | inr k => exact (mem_filter.mp hj).1
  have hsurj : (univ : Finset J).image f = U := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ hfi,card_univ,hcardJ]
  let a : I → C := fun i => f (Sum.inl i)
  have haI : Function.Injective a := fun i j h => Sum.inl.inj (hfi h)
  have ha (i : I) : a i ∈ L i := hfm (Sum.inl i)
  have hrest (i : I) : ∃ b, b ∈ L i ∧ b ≠ a i := by
    have hc := card_erase_add_one (ha i)
    rw [hrow] at hc
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((L i).erase (a i)).card by omega)
    exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1⟩
  choose b hb using hrest
  refine ⟨a,b,haI,?_,?_⟩
  · intro i j h
    by_contra hn
    let c := b i
    have hi : i ∈ occurs L c := mem_filter.mpr ⟨mem_univ _,(hb i).1⟩
    have hj : j ∈ occurs L c := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change b i ∈ L j
      rw [h]
      exact (hb j).1
    have he : occurs L c = {i,j} := by
      symm
      apply eq_of_subset_of_card_le
      · intro k hk
        rcases mem_insert.mp hk with h' | h'
        · exact h'.symm ▸ hi
        · exact (mem_singleton.mp h').symm ▸ hj
      · rw [card_pair hn]
        exact hfreq c
    have hcU : c ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,(hb i).1⟩
    rw [← hsurj] at hcU
    obtain ⟨k,_,hk⟩ := mem_image.mp hcU
    cases k with
    | inl k =>
      have hkL : c ∈ L k := hk ▸ ha k
      have hko : k ∈ occurs L c := mem_filter.mpr ⟨mem_univ _,hkL⟩
      rw [he] at hko
      simp only [mem_insert,mem_singleton] at hko
      rcases hko with hki | hkj
      · have hka : a i = c := by simpa [a,hki] using hk
        exact (hb i).2 hka.symm
      · have hka : a j = c := by simpa [a,hkj] using hk
        exact (hb j).2 (h.symm.trans hka.symm)
    | inr k =>
      have hsingle : c ∈ S := hk ▸ hfm (Sum.inr k)
      have h1 := (mem_filter.mp hsingle).2
      rw [he,card_pair hn] at h1
      omega
  · intro i
    have hne := (hb i).2.symm
    refine ⟨?_,hne⟩
    symm
    apply eq_of_subset_of_card_le
    · intro c hc
      rcases mem_insert.mp hc with h | h
      · exact h.symm ▸ ha i
      · exact (mem_singleton.mp h).symm ▸ (hb i).1
    · rw [hrow,card_pair hne]

end Main7A2.RowOrientation
#print axioms Main7A2.RowOrientation.orient_two_rows
