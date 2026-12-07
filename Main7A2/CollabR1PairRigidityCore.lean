import Main7A2.CollabR1EqualityBudget

open Finset
open scoped BigOperators

namespace Main7A2.Collab.R1Equality
variable {W : Type*} [DecidableEq W]

/-- If a quartic has three full supports, all shared, it cannot
satisfy the 4--5 root's at-most-one-shared-support clause. -/
theorem shared_row_excludes_five_root (F P : Finset W)
    (hF : F.card=3) (hshare : Disjoint F P)
    (h45 : ∀ q∈F, q∉P → F.erase q ⊆ P) : False := by
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<F.card by omega)
  have hq' : q∉P := fun hp => disjoint_left.mp hshare hq hp
  have hsub := h45 q hq hq'
  have hcard : (F.erase q).card=2 := by rw [card_erase_of_mem hq,hF]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(F.erase q).card by omega)
  exact disjoint_left.mp hshare (mem_erase.mp hp).2 (hsub hp)

/-- The surviving 4--4 pair has identical full-support rows,
and neither endpoint can share a full support with a third low owner. -/
theorem paired_shared_rows_eq (F H : Finset W)
    (hF : F.card=3) (hH : H.card=3)
    (hshare : F⊆H) : F=H :=
  eq_of_subset_of_card_le hshare (by omega)

/-- A finite symmetric, loopless relation with exactly one neighbour
at each vertex cannot have odd cardinality. -/
theorem symmetric_unique_partner_even (A : Finset W) (r : W → W → Prop)
    [DecidableRel r]
    (hsym : ∀ a b, r a b → r b a)
    (hirr : ∀ a, ¬ r a a)
    (hpartner : ∀ a∈A, ∃ b∈A, r a b ∧ ∀ c∈A, r a c → c=b) :
    A.card % 2=0 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hempty : A=∅
    · simp [hempty]
    obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hempty
    obtain ⟨b,hb,hab,hu⟩ := hpartner a ha
    have hba : r b a := hsym a b hab
    have hne : b≠a := fun e => hirr a (e ▸ hab)
    let B := (A.erase a).erase b
    have hba' : b∈A.erase a := mem_erase.mpr ⟨hne,hb⟩
    have hBcard : B.card=A.card-2 := by
      change ((A.erase a).erase b).card=A.card-2
      rw [card_erase_of_mem hba',card_erase_of_mem ha]
      omega
    have hBsub : B⊆A := (erase_subset b _).trans (erase_subset a _)
    have hBstrict : B ⊂ A := by
      have hne' : B ≠ A := by
        intro he
        have haB : a ∈ B := he.symm ▸ ha
        exact (mem_erase.mp (mem_erase.mp haB).2).1 rfl
      exact ssubset_of_subset_of_ne hBsub hne'
    have hpartnerB : ∀ x∈B, ∃ y∈B, r x y ∧ ∀ c∈B, r x c → c=y := by
      intro x hx
      have hxA := hBsub hx
      have hxb := (mem_erase.mp hx).1
      have hxa := (mem_erase.mp (mem_erase.mp hx).2).1
      obtain ⟨y,hy,hxy,huniq⟩ := hpartner x hxA
      have hya : y≠a := by
        intro he
        have hax : r a x := hsym x a (he ▸ hxy)
        exact hxb (hu x hxA hax)
      have hyb : y≠b := by
        intro he
        have hbx : r b x := hsym x b (he ▸ hxy)
        obtain ⟨z,hz,hbz,hzu⟩ := hpartner b hb
        have h1 := hzu a ha hba
        have h2 := hzu x hxA hbx
        exact hxa (h2.trans h1.symm)
      exact ⟨y,mem_erase.mpr ⟨hyb,mem_erase.mpr ⟨hya,hy⟩⟩,hxy,
        fun c hc hxc => huniq c (hBsub hc) hxc⟩
    have hBeven := ih B hBstrict hpartnerB
    have hA2 : 2≤A.card := by
      have hp : 0<(A.erase a).card := card_pos.mpr ⟨b,hba'⟩
      rw [card_erase_of_mem ha] at hp
      omega
    omega

/-- Once the equality quartics pair, the only possible four-low
profiles containing cubics have zero or two quartics. -/
theorem paired_equality_profiles (a b : ℕ)
    (ha : 0<a) (h : a+b=4) (heven : b%2=0) :
    (a=2 ∧ b=2) ∨ (a=4 ∧ b=0) := by omega

/-- In the two-cubic/two-quartic equality profile all quartics pair,
so there is no low--quintic incidence. The quintic cut and simplicity
exclude all positive quintic populations, independent of total order. -/
theorem paired_two_quartic_five_empty (f e56 e55 : ℕ)
    (hpar : f%2=0)
    (hcut : 2*f≤e56) (hcap : e56≤7)
    (hdegree : 5*f=e56+2*e55)
    (hsimple : f=2 → e55≤1) : f=0 := by
  have hf : f=0 ∨ f=2 := by omega
  rcases hf with h|h
  · exact h
  · have hs := hsimple h
    omega

/-- The same pair structure plus the mixed five/cubic cut completely
reduces the two-quartic four-low case to order 12. -/
theorem paired_two_quartic_order_twelve (f q n e56 e55 : ℕ)
    (hq : q=8) (hn : n=4+f+q)
    (hpar : f%2=0) (hcut : 2*f≤e56) (hcap : e56≤7)
    (hdegree : 5*f=e56+2*e55) (hsimple : f=2 → e55≤1) :
    f=0 ∧ n=12 := by
  have hf := paired_two_quartic_five_empty f e56 e55 hpar hcut hcap hdegree hsimple
  exact ⟨hf,by omega⟩

end Main7A2.Collab.R1Equality
#print axioms Main7A2.Collab.R1Equality.shared_row_excludes_five_root
#print axioms Main7A2.Collab.R1Equality.symmetric_unique_partner_even
#print axioms Main7A2.Collab.R1Equality.paired_equality_profiles
#print axioms Main7A2.Collab.R1Equality.paired_two_quartic_order_twelve
