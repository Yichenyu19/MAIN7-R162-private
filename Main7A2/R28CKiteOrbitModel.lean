import Main7A2.R28CTwoRemoteSwap
import Main7A2.NearOrbitNormalize
open Main7 Finset
namespace Main7A2.KiteOrbit
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev C := Fin 7
structure State where
  b : C
  a : C
  c : C
  d : C
  e : C
  g : C
  h : C
  deriving DecidableEq

def State.Valid (S : State) : Prop :=
  S.b ≠ S.a ∧ S.b ≠ S.c ∧ S.a ≠ S.c ∧
  S.a ≠ S.d ∧ S.a ≠ S.e ∧ S.c ≠ S.d ∧ S.c ≠ S.e ∧
  S.d ≠ S.e ∧ S.d ≠ S.g ∧ S.e ≠ S.g ∧ S.g ≠ S.h
instance (S : State) : Decidable S.Valid := by unfold State.Valid; infer_instance

def State.miss (S : State) (q : C) : Prop := q ≠ S.g ∧ q ≠ S.h
instance (S : State) (q : C) : Decidable (S.miss q) := by unfold State.miss; infer_instance

def State.Goal (S : State) : Prop :=
  S.miss S.b ∧ S.miss S.a ∧ S.miss S.c ∧ S.miss S.d ∧ S.miss S.e ∧
    (S.b = S.d ∨ S.b = S.e)
instance (S : State) : Decidable S.Goal := by unfold State.Goal; infer_instance

def State.eligible (S : State) (q : C) : Prop :=
  q ≠ S.b ∧ (S.miss q ∨ S.miss S.b)
instance (S : State) (q : C) : Decidable (S.eligible q) := by unfold State.eligible; infer_instance

def State.pair (S : State) (q r : C) : Prop := r = q ∨ r = S.b
instance (S : State) (q r : C) : Decidable (S.pair q r) := by unfold State.pair; infer_instance

/-- The only unknown is whether the donor lies in the selected union.
Known two-colour edges force equality of component membership. -/
def State.Allowed (S : State) (q : C) (root donor : Bool) : Prop :=
  ((S.pair q S.a ∨ S.pair q S.c) → donor = root) ∧
  (((S.pair q S.d ∨ S.pair q S.e) ∧ S.pair q S.g) → donor ≠ root) ∧
  (root = false → S.miss q → S.miss S.b → donor = false)
instance (S : State) (q : C) (root donor : Bool) : Decidable (S.Allowed q root donor) := by
  unfold State.Allowed; infer_instance

def State.next (S : State) (q : C) (root donor : Bool) : State :=
  let p := Equiv.swap q S.b
  ⟨if root then q else S.b,
    if root then p S.a else S.a,
    if root then p S.c else S.c,
    if donor then p S.d else S.d,
    if donor then p S.e else S.e,
    if root then S.g else p S.g,
    if root then S.h else p S.h⟩

def State.rename (S : State) (p : Equiv.Perm C) : State :=
  ⟨p S.b,p S.a,p S.c,p S.d,p S.e,p S.g,p S.h⟩

theorem rename_valid (S : State) (p : Equiv.Perm C) : (S.rename p).Valid ↔ S.Valid := by
  simp only [State.Valid,State.rename,ne_eq,p.injective.eq_iff]

def State.head (S : State) : State := S.rename (NearOrbit.normalizer S.b S.a S.c)

def nextPerm (pn : Equiv.Perm C × Nat) (a : C) : Equiv.Perm C × Nat :=
  let q := pn.1 a
  if pn.2 ≤ q.val then
    (pn.1.trans (Equiv.swap q (Fin.ofNat 7 pn.2)),pn.2+1)
  else pn

def tailPerm (S : State) : Equiv.Perm C :=
  (([S.d,S.e,S.g,S.h]).foldl nextPerm (Equiv.refl C,3)).1

def State.tail (S : State) : State := S.rename (tailPerm S)
def State.repr (S : State) : State := S.head.tail

theorem rename_comp (S : State) (p q : Equiv.Perm C) :
    (S.rename p).rename q = S.rename (p.trans q) := by rfl

theorem repr_rename (S : State) : ∃ p : Equiv.Perm C, S.repr = S.rename p := by
  refine ⟨(NearOrbit.normalizer S.b S.a S.c).trans (tailPerm S.head),?_⟩
  exact rename_comp S (NearOrbit.normalizer S.b S.a S.c) (tailPerm S.head)

theorem head_fields (S : State) (h : S.Valid) :
    S.head.b = 0 ∧ S.head.a = 1 ∧ S.head.c = 2 :=
  NearOrbit.normalizer_head S.b S.a S.c h.1 h.2.1 h.2.2.1

structure Row where
  state : State
  rank : Nat
  q : C
  root : Bool
  deriving DecidableEq

def rows : List Row := [
  ⟨⟨0,1,2,0,3,1,0⟩,2,2,true⟩,
  ⟨⟨0,1,2,0,3,1,2⟩,1,1,true⟩,
  ⟨⟨0,1,2,0,3,1,3⟩,1,1,true⟩,
  ⟨⟨0,1,2,0,3,1,4⟩,1,1,true⟩,
  ⟨⟨0,1,2,0,3,2,0⟩,2,1,true⟩,
  ⟨⟨0,1,2,0,3,2,1⟩,1,2,true⟩,
  ⟨⟨0,1,2,0,3,2,3⟩,1,2,true⟩,
  ⟨⟨0,1,2,0,3,2,4⟩,1,2,true⟩,
  ⟨⟨0,1,2,0,3,4,0⟩,7,2,true⟩,
  ⟨⟨0,1,2,0,3,4,1⟩,6,4,true⟩,
  ⟨⟨0,1,2,0,3,4,2⟩,6,4,true⟩,
  ⟨⟨0,1,2,0,3,4,3⟩,6,4,true⟩,
  ⟨⟨0,1,2,0,3,4,5⟩,0,0,true⟩,
  ⟨⟨0,1,2,3,0,1,0⟩,2,2,true⟩,
  ⟨⟨0,1,2,3,0,1,2⟩,1,1,true⟩,
  ⟨⟨0,1,2,3,0,1,3⟩,1,1,true⟩,
  ⟨⟨0,1,2,3,0,1,4⟩,1,1,true⟩,
  ⟨⟨0,1,2,3,0,2,0⟩,2,1,true⟩,
  ⟨⟨0,1,2,3,0,2,1⟩,1,2,true⟩,
  ⟨⟨0,1,2,3,0,2,3⟩,1,2,true⟩,
  ⟨⟨0,1,2,3,0,2,4⟩,1,2,true⟩,
  ⟨⟨0,1,2,3,0,4,0⟩,7,2,true⟩,
  ⟨⟨0,1,2,3,0,4,1⟩,6,4,true⟩,
  ⟨⟨0,1,2,3,0,4,2⟩,6,4,true⟩,
  ⟨⟨0,1,2,3,0,4,3⟩,6,4,true⟩,
  ⟨⟨0,1,2,3,0,4,5⟩,0,0,true⟩,
  ⟨⟨0,1,2,3,4,0,1⟩,5,2,true⟩,
  ⟨⟨0,1,2,3,4,0,2⟩,5,1,true⟩,
  ⟨⟨0,1,2,3,4,0,3⟩,5,1,true⟩,
  ⟨⟨0,1,2,3,4,0,4⟩,5,1,true⟩,
  ⟨⟨0,1,2,3,4,0,5⟩,1,3,true⟩,
  ⟨⟨0,1,2,3,4,1,0⟩,3,5,true⟩,
  ⟨⟨0,1,2,3,4,1,2⟩,4,2,true⟩,
  ⟨⟨0,1,2,3,4,1,3⟩,4,3,true⟩,
  ⟨⟨0,1,2,3,4,1,4⟩,4,4,true⟩,
  ⟨⟨0,1,2,3,4,1,5⟩,2,1,true⟩,
  ⟨⟨0,1,2,3,4,2,0⟩,3,5,true⟩,
  ⟨⟨0,1,2,3,4,2,1⟩,4,1,true⟩,
  ⟨⟨0,1,2,3,4,2,3⟩,4,3,true⟩,
  ⟨⟨0,1,2,3,4,2,4⟩,4,4,true⟩,
  ⟨⟨0,1,2,3,4,2,5⟩,2,2,true⟩,
  ⟨⟨0,1,2,3,4,5,0⟩,3,6,true⟩,
  ⟨⟨0,1,2,3,4,5,1⟩,4,1,true⟩,
  ⟨⟨0,1,2,3,4,5,2⟩,4,2,true⟩,
  ⟨⟨0,1,2,3,4,5,3⟩,6,5,true⟩,
  ⟨⟨0,1,2,3,4,5,4⟩,6,5,true⟩,
  ⟨⟨0,1,2,3,4,5,6⟩,2,5,true⟩
]

def chosen (S : State) : Prop := S ∈ rows.map Row.state
instance (S : State) : Decidable (chosen S) := by unfold chosen; infer_instance
def rank (S : State) : Nat := ((rows.find? (fun r => r.state == S)).map Row.rank).getD 0

def rowOK (r : Row) : Prop := r.state.Goal ∨
  (r.state.eligible r.q ∧ ∀ m : Bool, r.state.Allowed r.q r.root m →
    (r.state.next r.q r.root m).Valid →
    chosen (r.state.next r.q r.root m).repr ∧
    rank (r.state.next r.q r.root m).repr < rank r.state)
instance (r : Row) : Decidable (rowOK r) := by unfold rowOK; infer_instance

end Main7A2.KiteOrbit
