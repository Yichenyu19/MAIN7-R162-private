import Main7A2.TerminalColourBalance
import Main7A2.TwinParentAssignment

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] {H : SimpleGraph V} {k : ℕ}

private theorem unique_colour_endpoint (φ : ProperEdgeColouring H k) {v : V}
    {p q : Fin k} (hp : φ.Missing v p) (hq : ¬ φ.Missing v q) :
    ∃! w, (φ.twoColour p q).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hq
  refine ⟨w,⟨e,Or.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact False.elim (hp f hf)
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

/-- A2 five-parent restoration: break three equal missing colours by
a complete component avoiding the other root parent. -/
theorem balance_three_avoiding_fourth (φ : ProperEdgeColouring H k)
    {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d)
    {p q : Fin k} (hpq : p ≠ q)
    (ha : φ.Missing a p) (hb : φ.Missing b p) (hc : φ.Missing c p)
    (hd : φ.Missing d p)
    (hqa : ¬ φ.Missing a q) (hqb : ¬ φ.Missing b q)
    (hqc : ¬ φ.Missing c q) (hqd : ¬ φ.Missing d q) :
    ∃ root : V, ¬ (φ.twoColour p q).Reachable root d ∧
      ∃ u v w : Fin k,
        (u = p ∨ u = q) ∧ (v = p ∨ v = q) ∧ (w = p ∨ w = q) ∧
        ¬ (u = v ∧ u = w) ∧
        (φ.kempeSwap p q root).Missing a u ∧
        (φ.kempeSwap p q root).Missing b v ∧
        (φ.kempeSwap p q root).Missing c w ∧
        (φ.kempeSwap p q root).Missing d p := by
  classical
  by_cases h : (φ.twoColour p q).Reachable a d
  · have hbd' : ¬ (φ.twoColour p q).Reachable b d := by
      intro hb'
      exact φ.three_kempe_ends_separate hab had hbd
        (unique_colour_endpoint φ ha hqa)
        (unique_colour_endpoint φ hb hqb)
        (unique_colour_endpoint φ hd hqd) (h.trans hb'.symm) h
    obtain ⟨u,w,hu,hw,hs,hmb,hma,hmc⟩ :=
      balance_three_endpoints φ hab.symm hbc hac hpq hb ha hc hqb hqa hqc
    refine ⟨b,hbd',u,q,w,hu,Or.inr rfl,hw,?_,hma,hmb,hmc,
      (φ.missing_kempeSwap_of_not_reachable p q p b d hbd').2 hd⟩
    rcases hs with hh | hh
    · exact fun he => hpq (hh.symm.trans he.1)
    · exact fun he => hpq (hh.symm.trans (he.2.symm.trans he.1))
  · obtain ⟨v,w,hv,hw,hs,hma,hmb,hmc⟩ :=
      balance_three_endpoints φ hab hac hbc hpq ha hb hc hqa hqb hqc
    refine ⟨a,h,q,v,w,Or.inr rfl,hv,hw,?_,hma,hmb,hmc,
      (φ.missing_kempeSwap_of_not_reachable p q p a d h).2 hd⟩
    rcases hs with hh | hh
    · exact fun he => hpq (hh.symm.trans he.1.symm)
    · exact fun he => hpq (hh.symm.trans he.2.symm)

/-- Missing-colour labels after an actual complete exchange. A fresh
q is not one of the original parent labels. -/
noncomputable def adjustedMissing (φ : ProperEdgeColouring H k)
    (p q : Fin k) (root v : V) (r : Fin k) : Fin k := by
  classical
  exact if (φ.twoColour p q).Reachable root v then Equiv.swap p q r else r

theorem adjustedMissing_spec (φ : ProperEdgeColouring H k)
    (p q : Fin k) (root v : V) (r : Fin k) (hr : φ.Missing v r) :
    (φ.kempeSwap p q root).Missing v (adjustedMissing φ p q root v r) := by
  classical
  by_cases h : (φ.twoColour p q).Reachable root v
  · simp only [adjustedMissing,h,ite_true]
    apply (φ.missing_kempeSwap p q _ root v h).2
    simpa only [Equiv.swap_apply_self] using hr
  · simpa only [adjustedMissing,h,ite_false] using
      (φ.missing_kempeSwap_of_not_reachable p q r root v h).2 hr

theorem adjustedMissing_ne (φ : ProperEdgeColouring H k)
    (p q : Fin k) (root v w : V) {r s : Fin k}
    (hr : r ≠ q) (hs : s ≠ q) (hrs : r ≠ s) :
    adjustedMissing φ p q root v r ≠ adjustedMissing φ p q root w s := by
  classical
  by_cases hv : (φ.twoColour p q).Reachable root v <;>
    by_cases hw : (φ.twoColour p q).Reachable root w <;>
    simp only [adjustedMissing,hv,hw,ite_true,ite_false]
  · exact fun h => hrs ((Equiv.swap p q).injective h)
  · by_cases h : r = p
    · subst r
      simpa only [Equiv.swap_apply_left] using hs.symm
    · simpa only [Equiv.swap_apply_of_ne_of_ne h hr] using hrs
  · by_cases h : s = p
    · subst s
      simpa only [Equiv.swap_apply_left] using hr
    · simpa only [Equiv.swap_apply_of_ne_of_ne h hs] using hrs
  · exact hrs

end Main7A2
