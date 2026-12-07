import Main7A2.TwoVertices
import Main7A2.TerminalRestoration

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {k : ℕ}

private theorem balance_endpoint (φ : ProperEdgeColouring H k) {v : V}
    {p q : Fin k} (hp : φ.Missing v p) (hq : ¬ φ.Missing v q) :
    ∃! w, (φ.twoColour p q).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hq
  refine ⟨w,⟨e,Or.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact False.elim (hp f hf)
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

/-- Three distinct endpoints miss p and present q. A complete p/q
exchange from the first changes one or two, but never all three. -/
theorem balance_three_endpoints (φ : ProperEdgeColouring H k)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p q : Fin k} (hpq : p ≠ q)
    (ha : φ.Missing a p) (hb : φ.Missing b p) (hc : φ.Missing c p)
    (hqa : ¬ φ.Missing a q) (hqb : ¬ φ.Missing b q)
    (hqc : ¬ φ.Missing c q) :
    ∃ u v : Fin k,
      (u = p ∨ u = q) ∧ (v = p ∨ v = q) ∧ (u = p ∨ v = p) ∧
      (φ.kempeSwap p q a).Missing a q ∧
      (φ.kempeSwap p q a).Missing b u ∧
      (φ.kempeSwap p q a).Missing c v := by
  classical
  let ψ := φ.kempeSwap p q a
  have hma : ψ.Missing a q :=
    (φ.missing_kempeSwap p q q a a SimpleGraph.Reachable.rfl).2
      (by simpa only [Equiv.swap_apply_right] using ha)
  have hsep : ¬ ((φ.twoColour p q).Reachable a b ∧
      (φ.twoColour p q).Reachable a c) := by
    rintro ⟨rab,rac⟩
    exact φ.three_kempe_ends_separate hab hac hbc
      (balance_endpoint φ ha hqa) (balance_endpoint φ hb hqb)
      (balance_endpoint φ hc hqc) rab rac
  by_cases rab : (φ.twoColour p q).Reachable a b
  · have rac : ¬ (φ.twoColour p q).Reachable a c := fun h => hsep ⟨rab,h⟩
    exact ⟨q,p,Or.inr rfl,Or.inl rfl,Or.inr rfl,hma,
      (φ.missing_kempeSwap p q q a b rab).2
        (by simpa only [Equiv.swap_apply_right] using hb),
      (φ.missing_kempeSwap_of_not_reachable p q p a c rac).2 hc⟩
  · have hmb : ψ.Missing b p :=
      (φ.missing_kempeSwap_of_not_reachable p q p a b rab).2 hb
    by_cases rac : (φ.twoColour p q).Reachable a c
    · exact ⟨p,q,Or.inl rfl,Or.inr rfl,Or.inl rfl,hma,hmb,
        (φ.missing_kempeSwap p q q a c rac).2
          (by simpa only [Equiv.swap_apply_right] using hc)⟩
    · exact ⟨p,p,Or.inl rfl,Or.inl rfl,Or.inl rfl,hma,hmb,
        (φ.missing_kempeSwap_of_not_reachable p q p a c rac).2 hc⟩

theorem balance_preserves_third_colour (φ : ProperEdgeColouring H k)
    (p q r : Fin k) (root v : V) (hrp : r ≠ p) (hrq : r ≠ q)
    (hr : φ.Missing v r) : (φ.kempeSwap p q root).Missing v r := by
  by_cases h : (φ.twoColour p q).Reachable root v
  · exact (φ.missing_kempeSwap p q r root v h).2
      (by simpa only [Equiv.swap_apply_of_ne_of_ne hrp hrq] using hr)
  · exact (φ.missing_kempeSwap_of_not_reachable p q r root v h).2 hr

/-- Restore the missing-colour pairing of a four-parent group after
one actual Kempe swap. The fourth missing colour r stays fixed. -/
theorem balance_four_parent_colours (φ : ProperEdgeColouring H k)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {p q r : Fin k} (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (ha : φ.Missing a p) (hb : φ.Missing b p) (hc : φ.Missing c p)
    (hd : φ.Missing d r)
    (hqa : ¬ φ.Missing a q) (hqb : ¬ φ.Missing b q)
    (hqc : ¬ φ.Missing c q) :
    ∃ u v : Fin k,
      (φ.kempeSwap p q a).Missing a q ∧
      (φ.kempeSwap p q a).Missing b u ∧
      (φ.kempeSwap p q a).Missing c v ∧
      (φ.kempeSwap p q a).Missing d r ∧
      ((q ≠ u ∧ v ≠ r) ∨ (q ≠ v ∧ u ≠ r) ∨ (q ≠ r ∧ u ≠ v)) := by
  obtain ⟨u,v,hu,hv,hs,hma,hmb,hmc⟩ :=
    balance_three_endpoints φ hab hac hbc hpq ha hb hc hqa hqb hqc
  have hmd := balance_preserves_third_colour φ p q r a d hrp hrq hd
  refine ⟨u,v,hma,hmb,hmc,hmd,?_⟩
  rcases hs with he | he
  · subst u
    exact Or.inl ⟨hpq.symm,by rcases hv with h | h; exact h.trans_ne hrp.symm; exact h.trans_ne hrq.symm⟩
  · subst v
    exact Or.inr (Or.inl ⟨hpq.symm,by rcases hu with h | h; exact h.trans_ne hrp.symm; exact h.trans_ne hrq.symm⟩)

end Main7A2
