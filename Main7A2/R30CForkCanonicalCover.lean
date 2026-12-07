import Main7A2.R30CForkCanonicalWord
import Main7A2.R29CForkOrbitRows

namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def digits (m : Nat) : List C :=
  (List.finRange 7).filter (fun c => decide (c.val ≤ m))

def words (m : Nat) : Nat → List (List C)
  | 0 => [[]]
  | n+1 => (digits m).flatMap fun a =>
      (words (max m (a.val+1)) n).map (fun L => a :: L)

theorem word_mem (L : List C) (m : Nat) (h : BoundedWord m L) :
    L ∈ words m L.length := by
  induction L generalizing m with
  | nil => simp [words]
  | cons a L ih =>
    change a.val ≤ m ∧ BoundedWord (max m (a.val+1)) L at h
    apply List.mem_flatMap.mpr
    refine ⟨a,?_,List.mem_map.mpr ⟨L,ih _ h.2,rfl⟩⟩
    simp [digits,h.1]

def decode (d e : C) : List C → State
  | [p,q,h,j] => ⟨0,1,d,e,p,q,h,j⟩
  | _ => ⟨0,0,0,0,0,0,0,0⟩

def genHead (d e : C) (m : Nat) : List State :=
  ((words m 4).map (decode d e)).filter (fun S => decide (S.Valid ∧ S.Bad))

def generated : List State :=
  (genHead 0 2 3 ++ genHead 2 0 3) ++ genHead 2 3 4

theorem genHead_mem (d e p q h j : C) (m : Nat)
    (hb : BoundedWord m [p,q,h,j])
    (hv : (State.mk 0 1 d e p q h j).Valid)
    (hbad : (State.mk 0 1 d e p q h j).Bad) :
    State.mk 0 1 d e p q h j ∈ genHead d e m := by
  unfold genHead
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨[p,q,h,j],word_mem _ _ hb,rfl⟩,
    decide_eq_true ⟨hv,hbad⟩⟩

/-- Exact independent coverage of all canonical valid bad states.
Only restricted-growth words are generated, not all seven-colour words. -/
theorem canonical_mem_generated (S : State) (hc : S.Canonical)
    (hv : S.Valid) (hbad : S.Bad) : S ∈ generated := by
  have hh := canonical_head S hc hv
  rcases S with ⟨b,a,d,e,p,q,h,j⟩
  change b = 0 ∧ a = 1 ∧ ((d=0 ∧ e=2) ∨ (d=2 ∧ (e=0 ∨ e=3))) at hh
  rcases hh with ⟨rfl,rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl | rfl⟩⟩
  · have hb : BoundedWord 3 [p,q,h,j] := hc.2.2.2.2
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (genHead_mem 0 2 p q h j 3 hb hv hbad))))
  · have hb : BoundedWord 3 [p,q,h,j] := hc.2.2.2.2
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (genHead_mem 2 0 p q h j 3 hb hv hbad))))
  · have hb : BoundedWord 4 [p,q,h,j] := hc.2.2.2.2
    exact List.mem_append.mpr (Or.inr (genHead_mem 2 3 p q h j 4 hb hv hbad))

theorem generated_exact : generated = rows.map Row.state := by decide

theorem canonical_covered (S : State) (hc : S.Canonical)
    (hv : S.Valid) (hbad : S.Bad) : chosen S := by
  have h := canonical_mem_generated S hc hv hbad
  rw [generated_exact] at h
  exact h

end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.generated_exact
#print axioms Main7A2.ForkOrbit.canonical_covered
