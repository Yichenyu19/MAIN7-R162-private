import Main7A2.R29CForkOrbitModel

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
attribute [local instance] Classical.propDecidable
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {β : Fin k}

/-- Any actual Kempe swap of a beta table yields another beta table.
Only the root-chain case can alter the label. -/
theorem beta_arbitrary_swap (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (a b : Fin k) (hab : a ≠ b) (r : V) :
    ∃ U : AuditBetaPath.BetaTable G x y
      (if (T.col.twoColour a b).Reachable r y then Equiv.swap a b β else β),
      U.col = T.col.kempeSwap a b r := by
  classical
  let H := T.col.twoColour a b
  let ψ := T.col.kempeSwap a b r
  have link : β = a ∨ β = b → H.Reachable x y := by
    rintro (h | h)
    · subst a
      have h' := AuditBetaPath.root_link T hG hab.symm
      have he : T.col.twoColour b β = H := by
        ext v w
        exact exists_congr (fun _ => or_comm)
      exact he ▸ h'
    · subst b
      exact AuditBetaPath.root_link T hG hab
  by_cases hy : H.Reachable r y
  · rw [if_pos hy]
    refine ⟨⟨ψ,?_,?_⟩,rfl⟩
    · intro q
      by_cases hx : H.Reachable r x
      · rw [T.col.missing_kempeSwap a b q r x hx,T.missX]
        simp only [ne_eq,Equiv.swap_apply_eq_iff]
      · have hna : β ≠ a := fun h => hx (hy.trans (link (Or.inl h)).symm)
        have hnb : β ≠ b := fun h => hx (hy.trans (link (Or.inr h)).symm)
        rw [T.col.missing_kempeSwap_of_not_reachable a b q r x hx,T.missX,
          Equiv.swap_apply_of_ne_of_ne hna hnb]
    · intro q
      rw [T.col.missing_kempeSwap a b q r y hy,T.missY,Equiv.swap_apply_eq_iff]
  · rw [if_neg hy]
    refine ⟨⟨ψ,?_,?_⟩,rfl⟩
    · intro q
      by_cases hx : H.Reachable r x
      · have hna : β ≠ a := fun h => hy (hx.trans (link (Or.inl h)))
        have hnb : β ≠ b := fun h => hy (hx.trans (link (Or.inr h)))
        rw [T.col.missing_kempeSwap a b q r x hx,T.missX]
        simp only [ne_eq,Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne hna hnb]
      · exact (T.col.missing_kempeSwap_of_not_reachable a b q r x hx).trans (T.missX q)
    · intro q
      exact (T.col.missing_kempeSwap_of_not_reachable a b q r y hy).trans (T.missY q)

end Main7A2
#print axioms Main7A2.beta_arbitrary_swap
