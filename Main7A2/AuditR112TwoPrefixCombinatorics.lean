import Main7A2.AuditR111PrivatePrefixes
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {C : Type*} [DecidableEq C]
set_option maxHeartbeats 5000000

/-- A path using at most the two available physical common rows. -/
def TwoPrefix (a₀ a₁ b₀ b₁ n d : C) : Prop :=
  n = d ∨ (n = a₀ ∧ b₀ = d) ∨ (n = a₁ ∧ b₁ = d) ∨
  (n = a₀ ∧ b₀ = a₁ ∧ b₁ = d) ∨
  (n = a₁ ∧ b₁ = a₀ ∧ b₀ = d)

/-- Either a prefix exits to a non-R colour, or it can be traced
to a private terminal. Two N starts cannot terminate at the same
private label, by injectivity of the two heads. -/
theorem two_prefix_target
    (a₀ a₁ b₀ b₁ p q n₀ n₁ : C) (R : C → Prop)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (hp₀ : p ≠ a₀) (hp₁ : p ≠ a₁)
    (hq₀ : q ≠ a₀) (hq₁ : q ≠ a₁) (hpq : p ≠ q)
    (hne₀ : a₀ ≠ b₀) (hne₁ : a₁ ≠ b₁)
    (hn : n₀ ≠ n₁) (hn₀ : ¬ R n₀) (hn₁ : ¬ R n₁)
    (hc₀ : n₀ = a₀ ∨ n₀ = a₁ ∨ n₀ = p ∨ n₀ = q)
    (hc₁ : n₁ = a₀ ∨ n₁ = a₁ ∨ n₁ = p ∨ n₁ = q)
    (hr₀ : R b₀ → b₀ = a₀ ∨ b₀ = a₁ ∨ b₀ = p ∨ b₀ = q)
    (hr₁ : R b₁ → b₁ = a₀ ∨ b₁ = a₁ ∨ b₁ = p ∨ b₁ = q)
    (he₀ : (n₀ = a₀ ∨ n₁ = a₀) → R b₀)
    (he₁ : (n₀ = a₁ ∨ n₁ = a₁) → R b₁)
    (he₀₁ : (n₀ = a₀ ∨ n₁ = a₀) → b₀ = a₁ → R b₁)
    (he₁₀ : (n₀ = a₁ ∨ n₁ = a₁) → b₁ = a₀ → R b₀) :
    TwoPrefix a₀ a₁ b₀ b₁ n₀ p ∨ TwoPrefix a₀ a₁ b₀ b₁ n₁ p := by
  classical
  have reach₀ : TwoPrefix a₀ a₁ b₀ b₁ n₀ p ∨ TwoPrefix a₀ a₁ b₀ b₁ n₀ q := by
    unfold TwoPrefix
    rcases hc₀ with h | h | h | h
    · have hr := he₀ (.inl h)
      have h' := hr₀ hr
      rcases h' with h' | h' | h' | h'
      · exact False.elim (hne₀ h'.symm)
      · have hr' := he₀₁ (.inl h) h'
        have h'' := hr₁ hr'
        grind
      · grind
      · grind
    · have hr := he₁ (.inl h)
      have h' := hr₁ hr
      rcases h' with h' | h' | h' | h'
      · have hr' := he₁₀ (.inl h) h'
        have h'' := hr₀ hr'
        grind
      · exact False.elim (hne₁ h'.symm)
      · grind
      · grind
    · grind
    · grind
  have reach₁ : TwoPrefix a₀ a₁ b₀ b₁ n₁ p ∨ TwoPrefix a₀ a₁ b₀ b₁ n₁ q := by
    unfold TwoPrefix
    rcases hc₁ with h | h | h | h
    · have hr := he₀ (.inr h)
      have h' := hr₀ hr
      rcases h' with h' | h' | h' | h'
      · exact False.elim (hne₀ h'.symm)
      · have hr' := he₀₁ (.inr h) h'
        have h'' := hr₁ hr'
        grind
      · grind
      · grind
    · have hr := he₁ (.inr h)
      have h' := hr₁ hr
      rcases h' with h' | h' | h' | h'
      · have hr' := he₁₀ (.inr h) h'
        have h'' := hr₀ hr'
        grind
      · exact False.elim (hne₁ h'.symm)
      · grind
      · grind
    · grind
    · grind
  rcases reach₀ with h | h
  · exact .inl h
  rcases reach₁ with h' | h'
  · exact .inr h'
  unfold TwoPrefix at h h'
  grind

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.two_prefix_target
