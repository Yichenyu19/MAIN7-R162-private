import Main7A2.TwinParentAssignment
import Main7A2.TerminalColourBalance

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V}

/-- A2, two-terminal restoration: the root pair misses one common
colour, the nonroot pair misses distinct colours. Every parent has
exactly one missing colour. The four actual parent neighbourhoods
coincide. This produces a colouring permitting both pairs to be restored. -/
theorem two_pair_missing_assignment
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htbc : ∀ w, H.Adj b w ↔ H.Adj c w)
    (htbd : ∀ w, H.Adj b w ↔ H.Adj d w)
    (φ : ProperEdgeColouring H 7) {p r s : Fin 7}
    (ha : ∀ i, φ.Missing a i ↔ i = p)
    (hb : ∀ i, φ.Missing b i ↔ i = p)
    (hc : ∀ i, φ.Missing c i ↔ i = r)
    (hd : ∀ i, φ.Missing d i ↔ i = s)
    (hrs : r ≠ s) :
    ∃ ψ : ProperEdgeColouring H 7, ∃ i j l m : Fin 7,
      ψ.Missing a i ∧ ψ.Missing b j ∧ ψ.Missing c l ∧ ψ.Missing d m ∧
      i ≠ j ∧ l ≠ m := by
  classical
  have fresh (u v : Fin 7) : ∃ q, q ≠ u ∧ q ≠ v := by
    have hcard : ({u,v} : Finset (Fin 7)).card ≤ 2 := by
      calc
        _ ≤ ({v} : Finset (Fin 7)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have hlt : ({u,v} : Finset (Fin 7)).card < (univ : Finset (Fin 7)).card := by
      simp only [Finset.card_univ,Fintype.card_fin]
      omega
    obtain ⟨q,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨q,fun h => hn (by simp [h]),fun h => hn (by simp [h])⟩
  by_cases hpr : p = r
  · subst r
    obtain ⟨q,hqp,hqs⟩ := fresh p s
    obtain ⟨u,v,hma,hmb,hmc,hmd,hpair⟩ :=
      balance_four_parent_colours φ hab hac hbc hqp.symm hrs.symm hqs.symm
        ((ha p).2 rfl) ((hb p).2 rfl) ((hc p).2 rfl) ((hd s).2 rfl)
        (fun h => hqp ((ha q).1 h)) (fun h => hqp ((hb q).1 h))
        (fun h => hqp ((hc q).1 h))
    exact twin_four_assign hab hac had hbc hbd hcd htbc htbd
      (φ.kempeSwap p q a) hma hmb hmc hmd hpair
  · by_cases hps : p = s
    · subst s
      obtain ⟨q,hqp,hqr⟩ := fresh p r
      obtain ⟨u,v,hma,hmb,hmd,hmc,hpair⟩ :=
        balance_four_parent_colours φ hab had hbd hqp.symm hrs hqr.symm
          ((ha p).2 rfl) ((hb p).2 rfl) ((hd p).2 rfl) ((hc r).2 rfl)
          (fun h => hqp ((ha q).1 h)) (fun h => hqp ((hb q).1 h))
          (fun h => hqp ((hd q).1 h))
      obtain ⟨ψ,i,j,l,m,hi,hj,hl,hm,hij,hlm⟩ :=
        twin_four_assign hab had hac hbd hbc hcd.symm htbd htbc
          (φ.kempeSwap p q a) hma hmb hmd hmc hpair
      exact ⟨ψ,i,j,m,l,hi,hj,hm,hl,hij,hlm.symm⟩
    · exact twin_four_assign hab hac had hbc hbd hcd htbc htbd φ
        ((ha p).2 rfl) ((hb p).2 rfl) ((hc r).2 rfl) ((hd s).2 rfl)
        (Or.inr (Or.inl ⟨hpr,hps⟩))

end Main7A2
