import Main7A2.NearOrbitRepresentative
open Main7 Finset
namespace Main7A2.NearOrbit

/-- Present colours first, with second palette membership breaking ties.
This is an ordering of the two physical palette bits. -/
def tailScore (S : State) (a : C) : Nat :=
  (if a ∈ S.Z then 2 else 0) + (if a ∈ S.T then 1 else 0)

def fastTailPerm (S : State) : Equiv.Perm C :=
  let p : Equiv.Perm C := if 3 ≤ S.m.val then Equiv.swap S.m 3 else Equiv.refl C
  let T := S.rename p
  let q : Equiv.Perm C := if 3 ≤ T.l.val then
      Equiv.swap T.l (if 3 ≤ T.m.val then 4 else 3)
    else Equiv.refl C
  let U := T.rename q
  let pairs : List (C × C) := [(3,4),(4,5),(5,6),(3,4),(4,5),(3,4)]
  let r := pairs.foldl (fun acc (a,b) =>
    let W := U.rename acc
    if a ≠ W.m ∧ a ≠ W.l ∧ b ≠ W.m ∧ b ≠ W.l ∧ tailScore W a > tailScore W b
      then acc.trans (Equiv.swap a b) else acc) (Equiv.refl C)
  (p.trans q).trans r

def State.fastTailRepresentative (S : State) : State := S.rename (fastTailPerm S)
def State.fastRepresentative (S : State) : State := S.normalized.fastTailRepresentative

theorem fastRepresentative_rename (S : State) :
    ∃ p : Equiv.Perm C, S.fastRepresentative = S.rename p :=
  ⟨(normalizer S.b S.g S.c).trans (fastTailPerm S.normalized),
    rename_rename S (normalizer S.b S.g S.c) (fastTailPerm S.normalized)⟩

theorem chosen_fastRepresentative_of_head (same : Bool) (dz dt : Nat)
    (chosen : State → Prop)
    (cover : ∀ S : State, S.Valid same dz dt → S.Head → chosen S.fastTailRepresentative) :
    ∀ S : State, S.Valid same dz dt → chosen S.fastRepresentative := by
  intro S h
  exact cover S.normalized (normalized_valid h) (normalized_head h)

/-- Proof-carrying rows for all six domains. Stored palettes are missing
sets, not used sets. A rank zero for an unknown state does not justify
coverage: the separate exact state-membership check is compulsory. -/
structure CertRow where
  key : Nat
  state : State
  rank : Nat
  a : C
  b : C
  pivot : I

def certRank (rows : List CertRow) (S : State) : Nat :=
  ((rows.find? (fun r => r.key == S.presentKey)).map CertRow.rank).getD 0

def State.sameFields (S T : State) : Prop :=
  S.b = T.b ∧ S.g = T.g ∧ S.c = T.c ∧ S.m = T.m ∧ S.l = T.l ∧
  S.Z = T.Z ∧ S.T = T.T

instance (S T : State) : Decidable (S.sameFields T) := by
  unfold State.sameFields
  infer_instance

theorem sameFields_eq {S T : State} (h : S.sameFields T) : S = T := by
  rcases h with ⟨hb,hg,hc,hm,hl,hZ,hT⟩
  exact state_eq_of_fields hb hg hc hm hl hZ hT

def certChosen (rows : List CertRow) (S : State) : Prop :=
  ∃ r ∈ rows, r.key = S.presentKey ∧ r.state.sameFields S

instance (rows : List CertRow) (S : State) : Decidable (certChosen rows S) := by
  unfold certChosen
  infer_instance

def certRowOK (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) : Prop :=
  r.a ≠ r.b ∧ r.pivot ∈ active same ∧
  ∀ K ∈ (active same).powerset,
    r.state.Admissible same r.a r.b r.pivot K →
    r.state.rootOK same r.a r.b K →
    (r.state.swap same r.a r.b K).Valid same dz dt →
    certRank rows (r.state.swap same r.a r.b K).fastRepresentative <
      certRank rows r.state

instance (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) :
    Decidable (certRowOK rows same dz dt r) := by
  unfold certRowOK
  infer_instance

def certCheckRow (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) : Bool :=
  decide (certRowOK rows same dz dt r)

def certCoverZT (rows : List CertRow) (same : Bool) (dz dt : Nat) (Z T : Finset C) : Prop :=
  ∀ m l : C, (normalizedState m l Z T).Valid same dz dt →
    certChosen rows (normalizedState m l Z T).fastTailRepresentative

instance (rows : List CertRow) (same : Bool) (dz dt : Nat) (Z T : Finset C) :
    Decidable (certCoverZT rows same dz dt Z T) := by
  unfold certCoverZT
  infer_instance

theorem noOrbit_of_checked_rows (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (hrows : ∀ r ∈ rows, certRowOK rows same dz dt r)
    (hcover : ∀ Z T : Finset C, Z.card + dz = 7 → T.card + dt = 7 →
      (1 : C) ∉ Z → (same = true → Z = T) → certCoverZT rows same dz dt Z T) :
    NoOrbit same dz dt := by
  apply noOrbit_of_representative_rank same dz dt State.fastRepresentative
    (certChosen rows) (certRank rows) fastRepresentative_rename
  · apply chosen_fastRepresentative_of_head same dz dt
    intro S hv hh
    have h := eq_normalizedState_of_head S hh
    have hv' := hv
    rcases hv' with ⟨_,_,_,_,_,hz,_,hZ,hT,hSame⟩
    have hs : (1 : C) ∉ S.Z := by simpa [hh.2.1] using hz
    have hc := hcover S.Z S.T hZ hT hs (fun e => (hSame e).1)
    have hV : (normalizedState S.m S.l S.Z S.T).Valid same dz dt := h ▸ hv
    have ht := hc S.m S.l hV
    exact h.symm ▸ ht
  · intro S hv hS
    obtain ⟨r,hr,_,hfields⟩ := hS
    have he := sameFields_eq hfields
    obtain ⟨ha,hp,hw⟩ := hrows r hr
    refine ⟨r.a,r.b,ha,r.pivot,hp,?_⟩
    intro K hK hroot hnext
    rw [he] at hw
    exact hw K (Finset.mem_powerset.mpr hK.1) hK hroot hnext

end Main7A2.NearOrbit
