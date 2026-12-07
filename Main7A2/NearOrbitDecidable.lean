import Mathlib.Data.Fintype.Powerset
import Main7A2.NearOrbitNormalize

open Main7 Finset
namespace Main7A2.NearOrbit

instance (S : State) (same : Bool) (dz dt : Nat) :
    Decidable (S.Valid same dz dt) := by
  unfold State.Valid
  infer_instance

instance (same : Bool) : DecidablePred (State.known same) := by
  intro i
  unfold State.known
  infer_instance

instance (S : State) (same : Bool) (i : I) (q : C) :
    Decidable (S.missing same i q) := by
  unfold State.missing
  infer_instance

instance (S : State) (same : Bool) (i j : I) (q : C) :
    Decidable (S.edge same i j q) := by
  unfold State.edge
  infer_instance

instance (S : State) (same : Bool) (a b : C) (i : I) :
    Decidable (S.endpt same a b i) := by
  unfold State.endpt
  infer_instance

instance (S : State) (same : Bool) (a b : C) (U : Finset I) :
    Decidable (S.saturated same a b U) := by
  unfold State.saturated
  infer_instance

instance (S : State) (same : Bool) (a b : C) (r : I) (K : Finset I) :
    Decidable (S.Admissible same a b r K) := by
  unfold State.Admissible
  refine @instDecidableAnd _ _ ?_ ?_
  · infer_instance
  · refine @instDecidableAnd _ _ ?_ ?_
    · infer_instance
    · refine @instDecidableAnd _ _ ?_ ?_
      · infer_instance
      · refine @instDecidableAnd _ _ ?_ ?_
        · infer_instance
        · refine @instDecidableAnd _ _ ?_ ?_
          · infer_instance
          · refine @instDecidableAnd _ _ ?_ ?_
            · infer_instance
            · refine @instDecidableAnd _ _ ?_ ?_
              · infer_instance
              · exact decidable_of_iff (∀ U ∈ (active same).powerset,
                  S.saturated same a b U → (∃ i ∈ K, i ∈ U) → K ⊆ U)
                  (by simp only [Finset.mem_powerset])

instance (S : State) (same : Bool) (a b : C) (K : Finset I) :
    Decidable (S.rootOK same a b K) := by
  unfold State.rootOK
  infer_instance

instance (S : State) : Decidable S.Head := by
  unfold State.Head
  infer_instance

def normalizedState (m l : C) (Z T : Finset C) : State :=
  ⟨0,1,2,m,l,Z,T⟩

theorem eq_normalizedState_of_head (S : State) (h : S.Head) :
    S = normalizedState S.m S.l S.Z S.T := by
  apply state_eq_of_fields <;> try rfl
  exact h.1
  exact h.2.1
  exact h.2.2

end Main7A2.NearOrbit
