import Main7A2.R28CBetaRootSwap

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
attribute [local instance] Classical.propDecidable
variable {V : Type*} {P : SimpleGraph V} {k : ℕ}

/-- Swap the union of two actual components, treating coincident
components only once. The two-colour graph itself is unchanged. -/
noncomputable def swapTwoComponents (φ : ProperEdgeColouring P k)
    (a b : Fin k) (t z : V) : ProperEdgeColouring P k := by
  classical
  exact if (φ.twoColour a b).Reachable t z then φ.kempeSwap a b t
    else (φ.kempeSwap a b t).kempeSwap a b z

theorem swapTwoComponents_colour (φ : ProperEdgeColouring P k)
    (a b : Fin k) (t z : V) {v w : V} (e : P.Adj v w) :
    (swapTwoComponents φ a b t z).colour e =
      if (φ.twoColour a b).Reachable t v ∨ (φ.twoColour a b).Reachable z v
      then Equiv.swap a b (φ.colour e) else φ.colour e := by
  classical
  unfold swapTwoComponents
  by_cases h : (φ.twoColour a b).Reachable t z
  · rw [if_pos h]
    by_cases hv : (φ.twoColour a b).Reachable t v
    · rw [if_pos (Or.inl hv),φ.kempeSwap_colour_of_reachable a b e hv]
    · have hz : ¬ (φ.twoColour a b).Reachable z v := fun h' => hv (h.trans h')
      rw [if_neg (not_or.mpr ⟨hv,hz⟩),φ.kempeSwap_colour_of_not_reachable a b e hv]
  · rw [if_neg h]
    have hEq := φ.twoColour_kempeSwap a b t
    by_cases ht : (φ.twoColour a b).Reachable t v
    · have hz : ¬ (φ.twoColour a b).Reachable z v := fun h' => h (ht.trans h'.symm)
      rw [if_pos (Or.inl ht),(φ.kempeSwap a b t).kempeSwap_colour_of_not_reachable a b e
        (by rw [hEq]; exact hz),φ.kempeSwap_colour_of_reachable a b e ht]
    · by_cases hz : (φ.twoColour a b).Reachable z v
      · rw [if_pos (Or.inr hz),(φ.kempeSwap a b t).kempeSwap_colour_of_reachable a b e
          (by rw [hEq]; exact hz),φ.kempeSwap_colour_of_not_reachable a b e ht]
      · rw [if_neg (not_or.mpr ⟨ht,hz⟩),
          (φ.kempeSwap a b t).kempeSwap_colour_of_not_reachable a b e
          (by rw [hEq]; exact hz),φ.kempeSwap_colour_of_not_reachable a b e ht]

theorem swapTwoComponents_missing (φ : ProperEdgeColouring P k)
    (a b : Fin k) (t z v : V) (q : Fin k) :
    (swapTwoComponents φ a b t z).Missing v q ↔
      if (φ.twoColour a b).Reachable t v ∨ (φ.twoColour a b).Reachable z v
      then φ.Missing v (Equiv.swap a b q) else φ.Missing v q := by
  classical
  by_cases h : (φ.twoColour a b).Reachable t v ∨ (φ.twoColour a b).Reachable z v
  · rw [if_pos h]
    constructor
    · intro hm w e he
      apply hm e
      rw [swapTwoComponents_colour,if_pos h,he,Equiv.swap_apply_self]
    · intro hm w e he
      apply hm e
      rw [swapTwoComponents_colour,if_pos h] at he
      exact Equiv.swap_apply_eq_iff.mp he
  · rw [if_neg h]
    unfold Missing
    simp only [swapTwoComponents_colour,if_neg h]

variable [Fintype V] {G : SimpleGraph V} {x y t z : V} {β a : Fin k}

/-- Simultaneously exchange the two terminal stars while keeping the
root table and its beta label. Each physical component is swapped once. -/
theorem beta_swap_two_remote (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (hxy : x ≠ y) (ha : a ≠ β)
    (htx : t ≠ x) (hty : t ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (ht : T.col.Missing t a ∨ T.col.Missing t β)
    (hz : T.col.Missing z a ∨ T.col.Missing z β) :
    ∃ U : AuditBetaPath.BetaTable G x y β,
      (∀ v, v = t ∨ v = z → ∀ q, U.col.Missing v q ↔
        T.col.Missing v (Equiv.swap a β q)) ∧
      (∀ v, v = t ∨ v = z → ∀ w (e : (FanRoot G x y).Adj v w),
        U.col.colour e = Equiv.swap a β (T.col.colour e)) ∧
      (∀ v, (T.col.twoColour a β).Reachable y v → ∀ w
        (e : (FanRoot G x y).Adj v w), U.col.colour e = T.col.colour e) := by
  classical
  have ht' := beta_root_chain_avoids T hG hxy ha htx hty ht
  have hz' := beta_root_chain_avoids T hG hxy ha hzx hzy hz
  have noR (v : V) (hv : (T.col.twoColour a β).Reachable y v) :
      ¬ ((T.col.twoColour a β).Reachable t v ∨
        (T.col.twoColour a β).Reachable z v) := by
    rintro (h | h)
    · exact ht' (hv.trans h.symm)
    · exact hz' (hv.trans h.symm)
  let ψ := swapTwoComponents T.col a β t z
  let U : AuditBetaPath.BetaTable G x y β :=
    ⟨ψ,fun q => (by rw [swapTwoComponents_missing,if_neg
      (noR x (AuditBetaPath.root_link T hG ha).symm)]; exact T.missX q),
      fun q => (by rw [swapTwoComponents_missing,if_neg
        (noR y SimpleGraph.Reachable.rfl)]; exact T.missY q)⟩
  have sel (v : V) (hv : v = t ∨ v = z) :
      (T.col.twoColour a β).Reachable t v ∨
        (T.col.twoColour a β).Reachable z v := by
    rcases hv with rfl | rfl
    · exact Or.inl SimpleGraph.Reachable.rfl
    · exact Or.inr SimpleGraph.Reachable.rfl
  refine ⟨U,?_,?_,?_⟩
  · intro v hv q
    change ψ.Missing v q ↔ _
    rw [swapTwoComponents_missing,if_pos (sel v hv)]
  · intro v hv w e
    change ψ.colour e = _
    rw [swapTwoComponents_colour,if_pos (sel v hv)]
  · intro v hv w e
    change ψ.colour e = _
    rw [swapTwoComponents_colour,if_neg (noR v hv)]

end Main7A2
#print axioms Main7A2.swapTwoComponents_colour
#print axioms Main7A2.swapTwoComponents_missing
#print axioms Main7A2.beta_swap_two_remote
