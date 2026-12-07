import Main7A2.FiveParentPermutation

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V} {k : ℕ}

/-- A2's five-parent restoration, including the protection of the other
root parent. The returned exterior labels are from the SAME colour table;
distinct old labels different from the fresh colour stay distinct. -/
theorem five_parent_balance_assign {a b c d e A : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hAa : A ≠ a) (hAb : A ≠ b) (hAc : A ≠ c)
    (hAd : A ≠ d) (hAe : A ≠ e)
    (htab : ∀ w, H.Adj a w ↔ H.Adj b w)
    (htcd : ∀ w, H.Adj c w ↔ H.Adj d w)
    (htce : ∀ w, H.Adj c w ↔ H.Adj e w)
    (φ : ProperEdgeColouring H k) (χ : V → Fin k)
    {p r s q : Fin k} (hrp : r ≠ p) (hrs : r ≠ s)
    (hpq : p ≠ q) (hrq : r ≠ q)
    (hma : φ.Missing a p) (hmb : φ.Missing b r)
    (hmc : φ.Missing c s) (hmd : φ.Missing d r) (hme : φ.Missing e s)
    (hmA : φ.Missing A p) (hχA : χ A = p)
    (hqa : ¬ φ.Missing a q) (hqc : ¬ φ.Missing c q)
    (hqe : ¬ φ.Missing e q) (hqA : ¬ φ.Missing A q) :
    ∃ ψ : ProperEdgeColouring H k, ∃ f : V → Fin k, ∃ i j l m : Fin k,
      ψ.Missing a r ∧ ψ.Missing b i ∧ ψ.Missing c j ∧
      ψ.Missing d l ∧ ψ.Missing e m ∧ i ≠ j ∧ l ≠ m ∧ f A = p ∧
      (∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ≠ e →
        φ.Missing z (χ z) → ψ.Missing z (f z)) ∧
      (∀ z w, χ z ≠ q → χ w ≠ q → χ z ≠ χ w → f z ≠ f w) := by
  classical
  by_cases hsp : s = p
  · subst s
    obtain ⟨root,havoid,u,v,w,hu,hv,hw,hnot,ha,hc,he,hA⟩ :=
      balance_three_avoiding_fourth φ hac hae hce hAa.symm hAc.symm hpq
        hma hmc hme hmA hqa hqc hqe hqA
    let φ' := φ.kempeSwap p q root
    let f (z : V) := adjustedMissing φ p q root z (χ z)
    have hb : φ'.Missing b r := balance_preserves_third_colour φ p q r root b hrp hrq hmb
    have hd : φ'.Missing d r := balance_preserves_third_colour φ p q r root d hrp hrq hmd
    have hur : u ≠ r := by rcases hu with h | h <;> grind
    have hvr : v ≠ r := by rcases hv with h | h <;> grind
    have hwr : w ≠ r := by rcases hw with h | h <;> grind
    have hpair := four_colour_pairing u v r w
      (fun h => hur h.2) hnot (fun h => hur h.1) (fun h => hvr h.1)
    obtain ⟨ψ,i,j,l,m,ha',hb',hc',hd',he',hij,hlm,hkeep⟩ :=
      five_parent_assign_keep hab hac had hae hbc hbd hbe hcd hce hde
        htab htcd htce φ' ha hb hc hd he hpair
    refine ⟨ψ,f,i,j,l,m,ha',hb',hc',hd',he',hij,hlm,?_,?_,?_⟩
    · simp [f,adjustedMissing,havoid,hχA]
    · intro z hza hzb hzc hzd hze hz
      exact (hkeep z hza hzb hzc hzd hze _).2
        (adjustedMissing_spec φ p q root z (χ z) hz)
    · intro z w' hz hw' hn
      exact adjustedMissing_ne φ p q root z w' hz hw' hn
  · obtain ⟨ψ,i,j,l,m,ha',hb',hc',hd',he',hij,hlm,hkeep⟩ :=
      five_parent_assign_keep hab hac had hae hbc hbd hbe hcd hce hde
        htab htcd htce φ hma hmb hmc hmd hme (Or.inl ⟨Ne.symm hsp,hrs⟩)
    refine ⟨ψ,χ,i,j,l,m,ha',hb',hc',hd',he',hij,hlm,hχA,?_,?_⟩
    · intro z hza hzb hzc hzd hze hz
      exact (hkeep z hza hzb hzc hzd hze _).2 hz
    · intro z w _ _ hn
      exact hn

end Main7A2
