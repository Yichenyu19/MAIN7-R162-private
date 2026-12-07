import Main7.EdgeColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Logic.Equiv.Basic

namespace Main7.ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- 从实际正常色表中取恰好属于两个指定颜色的原边。 -/
def twoColour (φ : ProperEdgeColouring G k) (a b : Fin k) : SimpleGraph V where
  Adj v w := ∃ h : G.Adj v w, φ.colour h = a ∨ φ.colour h = b
  symm := ⟨fun _ _ ⟨h, hc⟩ ↦ ⟨h.symm, φ.symmetric h ▸ hc⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h.ne rfl⟩

/-- 点的实际入射原边中未使用的颜色。 -/
def Missing (φ : ProperEdgeColouring G k) (v : V) (a : Fin k) : Prop :=
  ∀ ⦃w : V⦄ (h : G.Adj v w), φ.colour h ≠ a

theorem reachable_iff_of_twoColour_adj (φ : ProperEdgeColouring G k) (a b : Fin k)
    {root v w : V} (h : (φ.twoColour a b).Adj v w) :
    (φ.twoColour a b).Reachable root v ↔ (φ.twoColour a b).Reachable root w :=
  ⟨fun hv ↦ hv.trans h.reachable, fun hw ↦ hw.trans h.symm.reachable⟩

/-- 交换指定点所在的完整双色连通分量，保留图的每一条物理边。 -/
noncomputable def kempeSwap (φ : ProperEdgeColouring G k) (a b : Fin k)
    (root : V) : ProperEdgeColouring G k := by
  classical
  refine
    { colour := fun {v w} h ↦
        if (φ.twoColour a b).Reachable root v then Equiv.swap a b (φ.colour h)
        else φ.colour h
      symmetric := ?_
      proper := ?_ }
  · intro v w h
    by_cases hc : φ.colour h = a ∨ φ.colour h = b
    · have hreach := φ.reachable_iff_of_twoColour_adj a b (root := root) ⟨h, hc⟩
      simp only [hreach, φ.symmetric h]
    · have hn1 : φ.colour h ≠ a := fun ha ↦ hc (.inl ha)
      have hn2 : φ.colour h ≠ b := fun hb ↦ hc (.inr hb)
      have hn1' : φ.colour h.symm ≠ a := (φ.symmetric h) ▸ hn1
      have hn2' : φ.colour h.symm ≠ b := (φ.symmetric h) ▸ hn2
      rw [Equiv.swap_apply_of_ne_of_ne hn1 hn2, Equiv.swap_apply_of_ne_of_ne hn1' hn2']
      simpa only [ite_self] using φ.symmetric h
  · intro v w u hvw hvu hne
    by_cases hv : (φ.twoColour a b).Reachable root v
    · simpa [hv] using φ.proper hvw hvu hne
    · simpa [hv] using φ.proper hvw hvu hne

theorem kempeSwap_colour_of_reachable (φ : ProperEdgeColouring G k) (a b : Fin k)
    {root v w : V} (h : G.Adj v w) (hv : (φ.twoColour a b).Reachable root v) :
    (φ.kempeSwap a b root).colour h = Equiv.swap a b (φ.colour h) := by
  classical
  simp [kempeSwap, hv]

theorem kempeSwap_colour_of_not_reachable (φ : ProperEdgeColouring G k) (a b : Fin k)
    {root v w : V} (h : G.Adj v w) (hv : ¬ (φ.twoColour a b).Reachable root v) :
    (φ.kempeSwap a b root).colour h = φ.colour h := by
  classical
  simp [kempeSwap, hv]

/-- 完整交换保持双色子图及其物理连通分量。 -/
theorem twoColour_kempeSwap (φ : ProperEdgeColouring G k) (a b : Fin k) (root : V) :
    (φ.kempeSwap a b root).twoColour a b = φ.twoColour a b := by
  classical
  ext v w
  change (∃ h : G.Adj v w,
    (φ.kempeSwap a b root).colour h = a ∨ (φ.kempeSwap a b root).colour h = b) ↔
    ∃ h : G.Adj v w, φ.colour h = a ∨ φ.colour h = b
  have heq (h : G.Adj v w) :
      ((φ.kempeSwap a b root).colour h = a ∨ (φ.kempeSwap a b root).colour h = b) ↔
      (φ.colour h = a ∨ φ.colour h = b) := by
    by_cases hv : (φ.twoColour a b).Reachable root v
    · rw [φ.kempeSwap_colour_of_reachable a b h hv]
      constructor
      · rintro (ha | hb)
        · exact .inr ((Equiv.swap a b).injective
            (ha.trans (Equiv.swap_apply_right a b).symm))
        · exact .inl ((Equiv.swap a b).injective
            (hb.trans (Equiv.swap_apply_left a b).symm))
      · rintro (ha | hb)
        · exact .inr (ha ▸ Equiv.swap_apply_left a b)
        · exact .inl (hb ▸ Equiv.swap_apply_right a b)
    · rw [φ.kempeSwap_colour_of_not_reachable a b h hv]
  exact exists_congr heq

/-- 分量内的缺色随两色互换，分量外的缺色不变。 -/
theorem missing_kempeSwap (φ : ProperEdgeColouring G k) (a b c : Fin k)
    (root v : V) (hv : (φ.twoColour a b).Reachable root v) :
    (φ.kempeSwap a b root).Missing v c ↔ φ.Missing v (Equiv.swap a b c) := by
  constructor
  · intro hm w hw hc
    apply hm hw
    rw [φ.kempeSwap_colour_of_reachable a b hw hv, hc, Equiv.swap_apply_self]
  · intro hm w hw hc
    apply hm hw
    have heq : (Equiv.swap a b) (φ.colour hw) = c :=
      (φ.kempeSwap_colour_of_reachable a b hw hv).symm.trans hc
    exact Equiv.swap_apply_eq_iff.mp heq

theorem missing_kempeSwap_of_not_reachable (φ : ProperEdgeColouring G k) (a b c : Fin k)
    (root v : V) (hv : ¬ (φ.twoColour a b).Reachable root v) :
    (φ.kempeSwap a b root).Missing v c ↔ φ.Missing v c := by
  unfold Missing
  simp only [φ.kempeSwap_colour_of_not_reachable a b _ hv]

/-- 在同一真实双色分量交换两次，逐边回到原色表。 -/
theorem kempeSwap_twice_colour (φ : ProperEdgeColouring G k) (a b : Fin k)
    (root : V) {v w : V} (h : G.Adj v w) :
    ((φ.kempeSwap a b root).kempeSwap a b root).colour h = φ.colour h := by
  by_cases hv : (φ.twoColour a b).Reachable root v
  · have hv' : ((φ.kempeSwap a b root).twoColour a b).Reachable root v := by
      simpa [twoColour_kempeSwap] using hv
    rw [kempeSwap_colour_of_reachable _ _ _ _ hv',
      kempeSwap_colour_of_reachable _ _ _ _ hv, Equiv.swap_apply_self]
  · have hv' : ¬ ((φ.kempeSwap a b root).twoColour a b).Reachable root v := by
      simpa [twoColour_kempeSwap] using hv
    rw [kempeSwap_colour_of_not_reachable _ _ _ _ hv',
      kempeSwap_colour_of_not_reachable _ _ _ _ hv]

end Main7.ProperEdgeColouring



