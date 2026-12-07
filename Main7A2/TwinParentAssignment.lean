import Main7A2.TerminalRestoration

open Main7

namespace Main7A2

variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {k : ℕ}

/-- Equal actual open neighbourhoods give an adjacency-preserving swap. -/
theorem twin_swap_preserves_adj {u v : V}
    (ht : ∀ w, H.Adj u w ↔ H.Adj v w) :
    ∀ x y, H.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔ H.Adj x y := by
  have row (x y : V) : H.Adj (Equiv.swap u v x) y ↔ H.Adj x y := by
    by_cases he : x = u
    · subst x
      rw [Equiv.swap_apply_left]
      exact (ht y).symm
    · by_cases hv : x = v
      · subst x
        rw [Equiv.swap_apply_right]
        exact ht y
      · rw [Equiv.swap_apply_of_ne_of_ne he hv]
  intro x y
  calc
    H.Adj (Equiv.swap u v x) (Equiv.swap u v y) ↔
        H.Adj x (Equiv.swap u v y) := row x _
    _ ↔ H.Adj (Equiv.swap u v y) x := ⟨fun h => h.symm,fun h => h.symm⟩
    _ ↔ H.Adj y x := row y x
    _ ↔ H.Adj x y := ⟨fun h => h.symm,fun h => h.symm⟩

/-- Assign a feasible partition of four missing colours to the original
physical pairs (a,b),(c,d) by at most one actual vertex swap. -/
theorem twin_four_assign {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htbc : ∀ w, H.Adj b w ↔ H.Adj c w)
    (htbd : ∀ w, H.Adj b w ↔ H.Adj d w)
    (φ : ProperEdgeColouring H k)
    {p q r s : Fin k}
    (ha : φ.Missing a p) (hb : φ.Missing b q)
    (hc : φ.Missing c r) (hd : φ.Missing d s)
    (hpairs : (p ≠ q ∧ r ≠ s) ∨ (p ≠ r ∧ q ≠ s) ∨ (p ≠ s ∧ q ≠ r)) :
    ∃ ψ : ProperEdgeColouring H k, ∃ i j l m : Fin k,
      ψ.Missing a i ∧ ψ.Missing b j ∧ ψ.Missing c l ∧ ψ.Missing d m ∧
      i ≠ j ∧ l ≠ m := by
  rcases hpairs with h | h | h
  · exact ⟨φ,p,q,r,s,ha,hb,hc,hd,h.1,h.2⟩
  · let σ := Equiv.swap b c
    let hσ := twin_swap_preserves_adj htbc
    let ψ := transportColouring φ σ hσ
    refine ⟨ψ,p,r,q,s,?_,?_,?_,?_,h.1,h.2⟩
    · exact (transportColouring_missing φ σ hσ a p).2
        (by simpa only [σ,Equiv.swap_apply_of_ne_of_ne hab hac] using ha)
    · exact (transportColouring_missing φ σ hσ b r).2 (by simpa only [σ,Equiv.swap_apply_left] using hc)
    · exact (transportColouring_missing φ σ hσ c q).2 (by simpa only [σ,Equiv.swap_apply_right] using hb)
    · exact (transportColouring_missing φ σ hσ d s).2 (by simpa only [σ,Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm] using hd)
  · let σ := Equiv.swap b d
    let hσ := twin_swap_preserves_adj htbd
    let ψ := transportColouring φ σ hσ
    refine ⟨ψ,p,s,r,q,?_,?_,?_,?_,h.1,h.2.symm⟩
    · exact (transportColouring_missing φ σ hσ a p).2
        (by simpa only [σ,Equiv.swap_apply_of_ne_of_ne hab had] using ha)
    · exact (transportColouring_missing φ σ hσ b s).2 (by simpa only [σ,Equiv.swap_apply_left] using hd)
    · exact (transportColouring_missing φ σ hσ c r).2 (by simpa only [σ,Equiv.swap_apply_of_ne_of_ne hbc.symm hcd] using hc)
    · exact (transportColouring_missing φ σ hσ d q).2 (by simpa only [σ,Equiv.swap_apply_right] using hb)

end Main7A2
