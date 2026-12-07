import Main7A2.AuditR112TwoPrefixCombinatorics
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {C : Type*}
set_option maxHeartbeats 5000000

def ExitLabel (a₀ a₁ p q c : C) : Prop :=
  c ≠ a₀ ∧ c ≠ a₁ ∧ c ≠ p ∧ c ≠ q

/-- One missing R colour forces a second path disjoint from
the N-prefix to the prescribed private terminal. At most
two rows exist: the two path lengths are (1,0), (2,0), (1,1). -/
theorem detached_patterns
    (a₀ a₁ b₀ b₁ p q r nₚ n_q : C) (N : C → Prop)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (hp₀ : p ≠ a₀) (hp₁ : p ≠ a₁)
    (hq₀ : q ≠ a₀) (hq₁ : q ≠ a₁) (hpq : p ≠ q)
    (hne₀ : a₀ ≠ b₀) (hne₁ : a₁ ≠ b₁)
    (hnp : N nₚ) (hnq : N n_q)
    (hrN : ¬ N r) (hbN₀ : ¬ N b₀) (hbN₁ : ¬ N b₁)
    (hr₀ : r ≠ b₀) (hr₁ : r ≠ b₁)
    (hr : r = a₀ ∨ r = a₁ ∨ r = p ∨ r = q)
    (hpre : TwoPrefix a₀ a₁ b₀ b₁ nₚ p)
    (hpre' : TwoPrefix a₀ a₁ b₀ b₁ n_q q) :
    (r = a₀ ∧
      ((nₚ = p ∧ ExitLabel a₀ a₁ p q b₀) ∨
       (nₚ = p ∧ b₀ = a₁ ∧ ExitLabel a₀ a₁ p q b₁) ∨
       (nₚ = a₁ ∧ b₁ = p ∧ ExitLabel a₀ a₁ p q b₀))) ∨
    (r = a₁ ∧
      ((nₚ = p ∧ ExitLabel a₀ a₁ p q b₁) ∨
       (nₚ = p ∧ b₁ = a₀ ∧ ExitLabel a₀ a₁ p q b₀) ∨
       (nₚ = a₀ ∧ b₀ = p ∧ ExitLabel a₀ a₁ p q b₁))) := by
  classical
  unfold TwoPrefix at hpre hpre'
  unfold ExitLabel
  rcases hr with hr | hr | hr | hr
  · grind
  · grind
  · grind
  · grind

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.detached_patterns
