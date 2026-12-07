import Main7A2.AdjacentTriangle

open Main7 Finset

namespace Main7A2

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A transposition either preserves a two-element set or replaces exactly
one member. The latter case supplies common and distinct private colours. -/
theorem pair_swap_cases {C : Type*} [DecidableEq C] (p q s t : C)
    (hne : p ≠ q) :
    (∀ c, (c = Equiv.swap s t p ∨ c = Equiv.swap s t q) ↔ (c = p ∨ c = q)) ∨
    ∃ r u v, u ≠ v ∧ u ≠ r ∧ v ≠ r ∧
      (r = Equiv.swap s t p ∨ r = Equiv.swap s t q) ∧
      (u = Equiv.swap s t p ∨ u = Equiv.swap s t q) ∧
      (r = p ∨ r = q) ∧ (v = p ∨ v = q) := by
  by_cases hsp : s = p
  · subst s
    by_cases htp : t = p
    · subst t
      left
      simp
    · by_cases htq : t = q
      · subst t
        left
        simp [or_comm]
      · have hfix : Equiv.swap p t q = q :=
          Equiv.swap_apply_of_ne_of_ne hne.symm (fun e => htq e.symm)
        right
        exact ⟨q,t,p,htp,htq,hne,Or.inr hfix.symm,
          Or.inl (Equiv.swap_apply_left p t).symm,Or.inr rfl,Or.inl rfl⟩
  · by_cases hsq : s = q
    · subst s
      by_cases htp : t = p
      · subst t
        left
        simp [or_comm]
      · by_cases htq : t = q
        · subst t
          left
          simp
        · have hfix : Equiv.swap q t p = p :=
            Equiv.swap_apply_of_ne_of_ne hne (fun e => htp e.symm)
          right
          exact ⟨p,t,q,htq,htp,hne.symm,Or.inl hfix.symm,
            Or.inr (Equiv.swap_apply_left q t).symm,Or.inl rfl,Or.inr rfl⟩
    · by_cases htp : t = p
      · subst t
        have hfix : Equiv.swap s p q = q :=
          Equiv.swap_apply_of_ne_of_ne (fun e => hsq e.symm) hne.symm
        right
        exact ⟨q,s,p,hsp,hsq,hne,Or.inr hfix.symm,
          Or.inl (Equiv.swap_apply_right s p).symm,Or.inr rfl,Or.inl rfl⟩
      · by_cases htq : t = q
        · subst t
          have hfix : Equiv.swap s q p = p :=
            Equiv.swap_apply_of_ne_of_ne (fun e => hsp e.symm) hne
          right
          exact ⟨p,s,q,hsq,hsp,hne.symm,Or.inl hfix.symm,
            Or.inr (Equiv.swap_apply_right s q).symm,Or.inl rfl,Or.inr rfl⟩
        · left
          intro c
          rw [Equiv.swap_apply_of_ne_of_ne (fun e => hsp e.symm) (fun e => htp e.symm),
            Equiv.swap_apply_of_ne_of_ne (fun e => hsq e.symm) (fun e => htq e.symm)]

/-- In the real deleted triangle of a noncolourable graph the family
of colourings with equal two-element missing sets is Kempe-closed. -/
theorem triangle_pair_closed {x a b : V}
    (hG : ¬ HasKColouring G k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    {φ : ProperEdgeColouring (triangleCore G x a b) k}
    (hf : ∃ p q, p ≠ q ∧ MissingPair φ a p q ∧ MissingPair φ b p q)
    (s t : Fin k) (root : V) :
    ∃ p q, p ≠ q ∧ MissingPair (φ.kempeSwap s t root) a p q ∧
      MissingPair (φ.kempeSwap s t root) b p q := by
  classical
  obtain ⟨p,q,hpq,ha,hb⟩ := hf
  let ψ := φ.kempeSwap s t root
  by_cases ra : (φ.twoColour s t).Reachable root a <;>
    by_cases rb : (φ.twoColour s t).Reachable root b
  · exact ⟨_,_,fun h => hpq ((Equiv.swap s t).injective h),
      missingPair_swap_on φ ha ra,missingPair_swap_on φ hb rb⟩
  · have hA := missingPair_swap_on φ ha ra
    have hB := missingPair_swap_off φ hb rb
    rcases pair_swap_cases p q s t hpq with he | ⟨r,u,v,huv,hur,hvr,hrA,huA,hrB,hvB⟩
    · exact ⟨p,q,hpq,fun c => (hA c).trans (he c),hB⟩
    · exact False.elim (hG (restore_triangle ψ (iso ψ) huv hur hvr
        ((hA u).2 huA) ((hB v).2 hvB) ((hA r).2 hrA) ((hB r).2 hrB)))
  · have hA := missingPair_swap_off φ ha ra
    have hB := missingPair_swap_on φ hb rb
    rcases pair_swap_cases p q s t hpq with he | ⟨r,u,v,huv,hur,hvr,hrB,huB,hrA,hvA⟩
    · exact ⟨p,q,hpq,hA,fun c => (hB c).trans (he c)⟩
    · exact False.elim (hG (restore_triangle ψ (iso ψ) huv.symm hvr hur
        ((hA v).2 hvA) ((hB u).2 huB) ((hA r).2 hrA) ((hB r).2 hrB)))
  · exact ⟨p,q,hpq,missingPair_swap_off φ ha ra,missingPair_swap_off φ hb rb⟩

/-- A2's complete two-colour lock, obtained from the closed family
without any assumption about a particular path chosen by a recolouring. -/
theorem triangle_parents_link {x a b : V}
    (hG : ¬ HasKColouring G k)
    (iso : ∀ φ : ProperEdgeColouring (triangleCore G x a b) k, ∀ c, φ.Missing x c)
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (hf : ∃ p q, p ≠ q ∧ MissingPair φ a p q ∧ MissingPair φ b p q)
    {s t : Fin k} (hs : ¬ φ.Missing a s) (ht : φ.Missing a t) :
    (φ.twoColour s t).Reachable a b := by
  let Family (χ : ProperEdgeColouring (triangleCore G x a b) k) :=
    ∃ p q, p ≠ q ∧ MissingPair χ a p q ∧ MissingPair χ b p q
  have closed : ∀ {χ}, Family χ → ∀ u v root, Family (χ.kempeSwap u v root) :=
    fun h u v root => triangle_pair_closed hG iso h u v root
  have equal : ∀ χ, Family χ → ∀ c, χ.Missing a c ↔ χ.Missing b c := by
    intro χ h c
    obtain ⟨p,q,_,ha,hb⟩ := h
    exact (ha c).trans (hb c).symm
  exact φ.rigidPair_reachable closed hf equal hs ht

end Main7A2
