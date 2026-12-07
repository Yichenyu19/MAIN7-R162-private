import Main7A2.NearOrbitPhysicalSlots

open Main7 Finset
namespace Main7A2.NearOrbit

abbrev I := Fin 6
abbrev C := Fin 7
def zIndex (same : Bool) : I := if same then 4 else 5
def active (same : Bool) : Finset I := if same then univ.erase 5 else univ

structure State where
  b : C
  g : C
  c : C
  m : C
  l : C
  Z : Finset C
  T : Finset C
  deriving DecidableEq

def State.Valid (S : State) (same : Bool) (dz dt : ℕ) : Prop :=
  S.b ≠ S.g ∧ S.b ≠ S.c ∧ S.g ≠ S.c ∧
  S.c ≠ S.m ∧ S.m ≠ S.l ∧
  S.g ∉ S.Z ∧ S.l ∉ S.T ∧
  S.Z.card + dz = 7 ∧ S.T.card + dt = 7 ∧
  (same = true → S.Z = S.T ∧ S.l ≠ S.g)

def State.known (same : Bool) (i : I) : Prop :=
  i = 0 ∨ i = 1 ∨ i = 4 ∨ i = zIndex same

def State.missing (S : State) (same : Bool) (i : I) (a : C) : Prop :=
  if i = 0 then a ≠ S.b ∧ a ≠ S.g
  else if i = 1 then a = S.b
  else if i = zIndex same then a ∈ S.Z
  else if i = 4 then a ∈ S.T
  else False

def State.edges (S : State) (same : Bool) : List (I × I × C) :=
  [(1,zIndex same,S.g),(1,2,S.c),(2,3,S.m),(3,4,S.l)]

def State.edge (S : State) (same : Bool) (i j : I) (a : C) : Prop :=
  (i,j,a) ∈ S.edges same ∨ (j,i,a) ∈ S.edges same

def State.endpt (S : State) (same : Bool) (a b : C) (i : I) : Prop :=
  State.known same i ∧
  ((S.missing same i a ∧ ¬ S.missing same i b) ∨
    (¬ S.missing same i a ∧ S.missing same i b))

def State.saturated (S : State) (same : Bool) (a b : C) (U : Finset I) : Prop :=
  ∀ i ∈ U, ∀ q, q = a ∨ q = b →
    S.missing same i q ∨ ∃ j ∈ U, S.edge same i j q

def State.Admissible (S : State) (same : Bool) (a b : C) (root : I) (K : Finset I) : Prop :=
  K ⊆ active same ∧ root ∈ K ∧
  (∀ i j q, S.edge same i j q → (q = a ∨ q = b) → (i ∈ K ↔ j ∈ K)) ∧
  (∀ q, q ≠ S.b → q ≠ S.g →
    ((a = q ∧ b = S.b) ∨ (a = S.b ∧ b = q)) → (0 ∈ K ↔ 1 ∈ K)) ∧
  (∀ q, q ∈ S.Z → ((a = q ∧ b = S.g) ∨ (a = S.g ∧ b = q)) →
    (zIndex same ∈ K ↔ (if q = S.b then 1 else 0 : I) ∈ K)) ∧
  (∀ i ∈ K, S.missing same i a → S.missing same i b → ∀ j ∈ K, j = i) ∧
  (∀ i ∈ K, ∀ j ∈ K, ∀ l ∈ K, i ≠ j → i ≠ l → j ≠ l →
    S.endpt same a b i → S.endpt same a b j → S.endpt same a b l → False) ∧
  (∀ U : Finset I, U ⊆ active same → S.saturated same a b U →
    (∃ i ∈ K, i ∈ U) → K ⊆ U)

def moved (a b : C) (K : Finset I) (i : I) (q : C) : C :=
  if i ∈ K then Equiv.swap a b q else q

def movedSet (a b : C) (K : Finset I) (i : I) (A : Finset C) : Finset C :=
  if i ∈ K then A.map (Equiv.swap a b).toEmbedding else A

def State.swap (S : State) (same : Bool) (a b : C) (K : Finset I) : State :=
  ⟨moved a b K 1 S.b, moved a b K 1 S.g, moved a b K 1 S.c,
   moved a b K 2 S.m, moved a b K 3 S.l,
   movedSet a b K (zIndex same) S.Z,movedSet a b K 4 S.T⟩

def State.rootOK (S : State) (same : Bool) (a b : C) (K : Finset I) : Prop :=
  ({moved a b K 0 S.b,moved a b K 0 S.g} : Finset C) =
    {(S.swap same a b K).b,(S.swap same a b K).g}

/-- This is the precise finite proof obligation, independent of graphs. -/
def NoOrbit (same : Bool) (dz dt : ℕ) : Prop :=
  ∀ X : Set State,
    (∀ S ∈ X, S.Valid same dz dt) →
    (∀ S ∈ X, ∀ a b : C, a ≠ b → ∀ root ∈ active same,
      ∃ K : Finset I, S.Admissible same a b root K ∧ S.rootOK same a b K ∧
        S.swap same a b K ∈ X) →
    X = ∅

/-- Sound minimal-rank proof principle. It does not trust an algorithm
that merely reports an empty fixed point. A finite rank witness must
cover every allowed outcome. -/
theorem noOrbit_of_rank (same : Bool) (dz dt : ℕ) (rank : State → ℕ)
    (witness : ∀ S : State, S.Valid same dz dt →
      ∃ a b : C, a ≠ b ∧ ∃ r ∈ active same,
        ∀ K, S.Admissible same a b r K → S.rootOK same a b K →
          (S.swap same a b K).Valid same dz dt →
          rank (S.swap same a b K) < rank S) : NoOrbit same dz dt := by
  classical
  intro X hv hs
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have descend (n : ℕ) : ∀ U ∈ X, rank U = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU he
      obtain ⟨a,b,hab,r,hr,hw⟩ := witness U (hv U hU)
      obtain ⟨K,hK,hroot,hmem⟩ := hs U hU a b hab r hr
      have hlt := hw K hK hroot (hv _ hmem)
      exact ih _ (he ▸ hlt) _ hmem rfl
  exact descend (rank S) S hS rfl

end Main7A2.NearOrbit
