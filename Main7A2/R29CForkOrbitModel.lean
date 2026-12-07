import Main7A2.R28CKiteOrbitModel
import Mathlib.Data.Fintype.Powerset
open Main7 Finset
namespace Main7A2.ForkOrbit
abbrev C := Fin 7
abbrev I := Fin 7
structure State where
  b : C
  a : C
  d : C
  e : C
  p : C
  q : C
  h : C
  j : C
  deriving DecidableEq

def State.Valid (S : State) : Prop :=
  S.b ≠ S.a ∧ S.a ≠ S.d ∧ S.a ≠ S.e ∧ S.d ≠ S.e ∧
    S.d ≠ S.p ∧ S.e ≠ S.q ∧ S.p ≠ S.h ∧ S.q ≠ S.j
instance (S : State) : Decidable S.Valid := by unfold State.Valid; infer_instance
def State.Bad (S : State) : Prop := S.p ≠ S.q ∧ S.p ≠ S.j ∧ S.q ≠ S.h
instance (S : State) : Decidable S.Bad := by unfold State.Bad; infer_instance

def State.mt (S : State) (c : C) : Prop := c ≠ S.p ∧ c ≠ S.h
def State.mz (S : State) (c : C) : Prop := c ≠ S.q ∧ c ≠ S.j
instance (S : State) (c : C) : Decidable (S.mt c) := by unfold State.mt; infer_instance
instance (S : State) (c : C) : Decidable (S.mz c) := by unfold State.mz; infer_instance

def State.Goal (S : State) : Prop :=
  (S.b = S.d ∧ S.p = S.e ∧ S.mt S.a ∧ S.mt S.q ∧ S.mt S.b ∧
    S.mz S.a ∧ S.mz S.e ∧ S.mz S.b) ∨
  (S.b = S.e ∧ S.q = S.d ∧ S.mz S.a ∧ S.mz S.p ∧ S.mz S.b ∧
    S.mt S.a ∧ S.mt S.d ∧ S.mt S.b)
instance (S : State) : Decidable S.Goal := by unfold State.Goal; infer_instance

def State.missing (S : State) (v : I) (c : C) : Prop :=
  if v = 0 then c ≠ S.b else if v = 1 then c = S.b
  else if v = 4 then S.mt c else if v = 6 then S.mz c else False
instance (S : State) (v : I) (c : C) : Decidable (S.missing v c) := by
  unfold State.missing; infer_instance

def known (v : I) : Prop := v = 0 ∨ v = 1 ∨ v = 4 ∨ v = 6
instance (v : I) : Decidable (known v) := by unfold known; infer_instance

def State.endpoint (S : State) (a b : C) (v : I) : Prop :=
  (S.missing v a ∧ ¬ S.missing v b) ∨ (¬ S.missing v a ∧ S.missing v b)
instance (S : State) (a b : C) (v : I) : Decidable (S.endpoint a b v) := by
  unfold State.endpoint; infer_instance

def State.edges (S : State) : List (I × I × C) :=
  [(1,2,S.a),(2,3,S.d),(2,5,S.e),(3,4,S.p),(5,6,S.q)]

def pair (a b c : C) : Prop := c = a ∨ c = b
instance (a b c : C) : Decidable (pair a b c) := by unfold pair; infer_instance

def State.Admissible (S : State) (a b : C) (r : I) (K : Finset I) : Prop :=
  r ∈ K ∧
  (pair a b S.b → (0 ∈ K ↔ 1 ∈ K)) ∧
  (∀ E ∈ S.edges, pair a b E.2.2 → (E.1 ∈ K ↔ E.2.1 ∈ K)) ∧
  (∀ v ∈ K, known v → S.missing v a → S.missing v b → K ⊆ {v}) ∧
  ((K.filter fun v => known v ∧ S.endpoint a b v).card ≤ 2)
instance (S : State) (a b : C) (r : I) (K : Finset I) :
    Decidable (S.Admissible a b r K) := by
  unfold State.Admissible
  refine @instDecidableAnd _ _ ?_ ?_
  · infer_instance
  · refine @instDecidableAnd _ _ ?_ ?_
    · infer_instance
    · refine @instDecidableAnd _ _ ?_ ?_
      · infer_instance
      · refine @instDecidableAnd _ _ ?_ ?_
        · infer_instance
        · infer_instance

def moved (a b : C) (K : Finset I) (v : I) (c : C) : C :=
  if v ∈ K then Equiv.swap a b c else c
def State.next (S : State) (a b : C) (K : Finset I) : State :=
  ⟨moved a b K 1 S.b,moved a b K 1 S.a,moved a b K 2 S.d,
   moved a b K 2 S.e,moved a b K 4 S.p,moved a b K 6 S.q,
   moved a b K 4 S.h,moved a b K 6 S.j⟩

def State.rename (S : State) (p : Equiv.Perm C) : State :=
  ⟨p S.b,p S.a,p S.d,p S.e,p S.p,p S.q,p S.h,p S.j⟩
theorem rename_valid (S : State) (p : Equiv.Perm C) : (S.rename p).Valid ↔ S.Valid := by
  simp only [State.Valid,State.rename,ne_eq,p.injective.eq_iff]
theorem rename_bad (S : State) (p : Equiv.Perm C) : (S.rename p).Bad ↔ S.Bad := by
  simp only [State.Bad,State.rename,ne_eq,p.injective.eq_iff]

def third (S : State) : C := if S.d = S.b then S.e else S.d
def State.head (S : State) : State := S.rename (NearOrbit.normalizer S.b S.a (third S))
def tailPerm (S : State) : Equiv.Perm C :=
  (([S.d,S.e,S.p,S.q,S.h,S.j]).foldl KiteOrbit.nextPerm (Equiv.refl C,3)).1
def State.tail (S : State) : State := S.rename (tailPerm S)
def State.repr (S : State) : State := S.head.tail
theorem rename_comp (S : State) (p q : Equiv.Perm C) :
    (S.rename p).rename q = S.rename (p.trans q) := by rfl
theorem repr_rename (S : State) : ∃ p : Equiv.Perm C, S.repr = S.rename p := by
  refine ⟨(NearOrbit.normalizer S.b S.a (third S)).trans (tailPerm S.head),?_⟩
  exact rename_comp S (NearOrbit.normalizer S.b S.a (third S)) (tailPerm S.head)

structure Row where
  state : State
  rank : Nat
  A : C
  B : C
  pivot : I
  deriving DecidableEq

end Main7A2.ForkOrbit
