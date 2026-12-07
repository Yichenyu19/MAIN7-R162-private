import Main7A2.DonorCapacity

open Main7 Finset

namespace Main7A2

variable {V I : Type*} [Fintype V] [Fintype I] {H : SimpleGraph V}

/-- A fixed root with at least four distinct nonroot terminals is impossible,
assuming the actual chosen legs satisfy the universal first cross rule.
In particular this uses the triple selection theorem, not an injection
assumption on the colours. -/
theorem rooted_nonroot_card_le_three
    (terminal : I → V) (hinj : Function.Injective terminal)
    (L : ∀ i, TerminalLegs H (terminal i))
    (cross : ∀ i j, i ≠ j → CrossRule (L i) (L j))
    (φ : ProperEdgeColouring H 7) : Fintype.card I ≤ 3 := by
  classical
  by_contra h
  have hlarge : 3 < Fintype.card I := by omega
  let p : I → Fin 7 := fun i => (L i).selected φ
  let q : I → Fin 7 := fun i => (L i).other φ
  have pinj : Set.InjOn p (↑(univ : Finset I) : Set I) := by
    intro i hi j hj hp
    by_contra hij
    have hc : ({i,j} : Finset I).card < (univ : Finset I).card := by
      simp [hij]
      omega
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    have hzi : z ≠ i := fun e => hz (by simp [e])
    have hzj : z ≠ j := fun e => hz (by simp [e])
    exact (three_selected_pair_ne (L i) (L j) (L z)
      (fun e => hij (hinj e)) (fun e => hzi (hinj e).symm)
      (fun e => hzj (hinj e).symm)
      (cross i j hij) (cross i z hzi.symm) (cross j z hzj.symm) φ) hp
  have hcross : ∀ i ∈ (univ : Finset I), ∀ j ∈ (univ : Finset I), i ≠ j →
      q i = p j ∨ q j = p i := by
    intro i hi j hj hij
    exact cross_other (L i) (L j) (cross i j hij) φ
      (fun e => hij (pinj (by simp) (by simp) e))
  have hc := cross_selection_card_le_three (univ : Finset I) p q pinj hcross
  rw [Finset.card_univ] at hc
  omega

/-- A physical donor meeting t distinct terminals, d of them doubly.
The preceding root-specific lemmas supply the three upper bounds.
This last arithmetic consequence never treats independently chosen
colourings as a common colour table. -/
theorem donor_capacity_classification (t d : ℕ)
    (hd : d ≤ t) (ht : t ≤ 4)
    (hfour : t = 4 → d = 0) (hthree : t = 3 → d ≤ 2) :
    t + d ≤ 5 ∧ (t + d = 5 → t = 3 ∧ d = 2) := by
  omega

end Main7A2
