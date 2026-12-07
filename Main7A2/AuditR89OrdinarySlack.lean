import Main7A2.AuditR89OrdinaryJointLoss
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}

/-- The ordinary cross-owner budget without an additional
specified owner. Empty targets reduce to the R88 capacity. -/
theorem ordinary_cross_loss (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v)) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card + K.card ≤ (Pure G s x).card := by
  classical
  by_cases he : K.Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨hys,hyx,hy,_⟩ := ho v hv
    have h := ordinary_joint_loss hc hS e hs hx K hK hK6 owner ho hys hyx hy
    omega
  · have hk : K.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp he)
    rw [hk,Nat.add_zero]
    exact capacity hc e hs hx

/-- Paper's exact signed slack form, with the strengthened
adjacent-owner contribution. -/
theorem ordinary_joint_slack (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v))
    {y : V} (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5) :
    (K.card:ℤ) ≤ (Pure G s x).card - (DoubleLow G s x).card - (NonSix G s x).card - 1 ∧
    (K.card:ℤ) + (CommonPure G s x y).card + (if G.Adj s y then 1 else 0) ≤
      (Pure G s x).card - (DoubleLow G s x).card - (NonSix G s x).card := by
  classical
  have h := ordinary_joint_loss hc hS e hs hx K hK hK6 owner ho hys hyx hy
  by_cases hey : G.Adj s y <;> simp [hey] at h ⊢ <;> omega

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.ordinary_cross_loss
#print axioms Main7A2.AuditSpecial.TwoProjection.ordinary_joint_slack
