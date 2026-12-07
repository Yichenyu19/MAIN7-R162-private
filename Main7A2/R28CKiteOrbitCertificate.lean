import Main7A2.R28CKiteOrbitModel

namespace Main7A2.KiteOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Each row is checked using ordinary kernel reduction. -/
theorem rows_checked : ∀ r ∈ rows, rowOK r := by decide

theorem rows_root : ∀ r ∈ rows, r.root = true := by decide

/-- Complete coverage after the first three distinct colours are fixed.
The four remaining colours range independently over all seven labels. -/
def headCover (d e : C) : Prop :=
  ∀ g h : C, (State.mk 0 1 2 d e g h).Valid →
    chosen (State.mk 0 1 2 d e g h).tail
instance (d e : C) : Decidable (headCover d e) := by
  unfold headCover; infer_instance

theorem cover_all_head : ∀ d e : C, headCover d e := by
  intro d e
  fin_cases d <;> fin_cases e <;> decide

theorem covered (S : State) (hv : S.Valid) : chosen S.repr := by
  have hh := head_fields S hv
  have hh' : S.head = State.mk 0 1 2 S.head.d S.head.e S.head.g S.head.h := by
    generalize S.head = A at hh ⊢
    cases A with
    | mk b a c d e g h =>
      change b = 0 ∧ a = 1 ∧ c = 2 at hh
      rcases hh with ⟨rfl,rfl,rfl⟩
      rfl
  have hv' : S.head.Valid := (rename_valid S _).2 hv
  unfold State.repr
  rw [hh']
  exact cover_all_head _ _ _ _ (hh' ▸ hv')

/-- An actual family closed under global relabelling and complete root
swaps cannot consist entirely of non-normalized kite tables. -/
theorem no_bad_family (X : Set State)
    (hv : ∀ S ∈ X, S.Valid)
    (hgoal : ∀ S ∈ X, ¬ S.Goal)
    (hren : ∀ S ∈ X, ∀ p : Equiv.Perm C, S.rename p ∈ X)
    (hstep : ∀ S ∈ X, ∀ q, S.eligible q →
      ∃ m : Bool, S.Allowed q true m ∧ S.next q true m ∈ X) :
    X = ∅ := by
  classical
  have canonMem (S : State) (hS : S ∈ X) : S.repr ∈ X := by
    obtain ⟨p,hp⟩ := repr_rename S
    rw [hp]
    exact hren S hS p
  have descend (n : Nat) : ∀ S ∈ X, chosen S → rank S = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hc hn
      obtain ⟨r,hr,he⟩ := List.mem_map.mp hc
      subst S
      have hrow := (rows_checked r hr).resolve_left (hgoal r.state hS)
      obtain ⟨m,hm,hmem⟩ := hstep r.state hS r.q hrow.1
      have hrtrue := rows_root r hr
      have hcheck := hrow.2 m (hrtrue.symm ▸ hm)
        (hrtrue.symm ▸ hv _ hmem)
      rw [hrtrue] at hcheck
      exact ih _ (hn ▸ hcheck.2) _ (canonMem _ hmem) hcheck.1 rfl
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  exact descend _ _ (canonMem S hS) (covered S (hv S hS)) rfl

end Main7A2.KiteOrbit
#print axioms Main7A2.KiteOrbit.rows_checked
#print axioms Main7A2.KiteOrbit.cover_all_head
#print axioms Main7A2.KiteOrbit.no_bad_family
