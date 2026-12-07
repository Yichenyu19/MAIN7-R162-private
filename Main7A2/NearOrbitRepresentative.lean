import Main7A2.NearOrbitDecidable

open Main7 Finset
namespace Main7A2.NearOrbit

/-- More general than the fixed-head theorem: the representative selector
only has to return an honest global colour permutation. The certificate
itself proves membership in the finite family of chosen representatives. -/
theorem noOrbit_of_representative_rank (same : Bool) (dz dt : ℕ)
    (repr : State → State) (chosen : State → Prop) (rank : State → ℕ)
    (rename_repr : ∀ S : State, ∃ p : Equiv.Perm C, repr S = S.rename p)
    (chosen_repr : ∀ S : State, S.Valid same dz dt → chosen (repr S))
    (witness : ∀ S : State, S.Valid same dz dt → chosen S →
      ∃ a b : C, a ≠ b ∧ ∃ r ∈ active same,
        ∀ K, S.Admissible same a b r K → S.rootOK same a b K →
          (S.swap same a b K).Valid same dz dt →
          rank (repr (S.swap same a b K)) < rank S) :
    NoOrbit same dz dt := by
  classical
  intro X hv hs
  let Y : Set State := {U | ∃ S ∈ X, ∃ p : Equiv.Perm C, U = S.rename p ∧ chosen U}
  have descend (n : ℕ) : ∀ U ∈ Y, rank U = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU he
      obtain ⟨S,hS,p,hUS,hchosen⟩ := hU
      subst U
      have hV := (rename_valid S p same dz dt).2 (hv S hS)
      obtain ⟨a,b,hab,r,hr,hw⟩ := witness (S.rename p) hV hchosen
      let a' := p.symm a
      let b' := p.symm b
      have ha : p a' = a := p.apply_symm_apply a
      have hb : p b' = b := p.apply_symm_apply b
      have hab' : a' ≠ b' := by
        intro h
        exact hab (ha.symm.trans ((congrArg p h).trans hb))
      obtain ⟨K,hK,hroot,hmem⟩ := hs S hS a' b' hab' r hr
      have hK' := (rename_admissible S p same a' b' r K).2 hK
      have hroot' := (rename_rootOK S p same a' b' K).2 hroot
      have hswap := rename_swap S p same a' b' K
      rw [ha,hb] at hK' hroot' hswap
      have hV' : ((S.rename p).swap same a b K).Valid same dz dt := by
        rw [hswap]
        exact (rename_valid _ p same dz dt).2 (hv _ hmem)
      have hlt := hw K hK' hroot' hV'
      obtain ⟨q,hq⟩ := rename_repr ((S.rename p).swap same a b K)
      let W := repr ((S.rename p).swap same a b K)
      have hYW : W ∈ Y := by
        refine ⟨S.swap same a' b' K,hmem,p.trans q,?_,chosen_repr _ hV'⟩
        dsimp only [W]
        rw [hq,← rename_rename,hswap]
      exact ih _ (he ▸ hlt) W hYW rfl
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨p,hp⟩ := rename_repr S
  have hY : repr S ∈ Y := ⟨S,hS,p,hp,chosen_repr S (hv S hS)⟩
  exact descend _ _ hY rfl

/-- The lexicographic key is on present masks, as in the R17 certificate.
No theorem asserting injectivity or canonical uniqueness is required:
the finite certificate checks the selected actual state. -/
def colourMask (Z : Finset C) : Nat := ∑ c ∈ Z, 2^c.val

def State.presentKey (S : State) : Nat :=
  ((S.m.val * 7 + S.l.val) * 128 + (127-colourMask S.Z))*128 + (127-colourMask S.T)

def tailPerms : List (Equiv.Perm C) :=
  ([3,4,5,6] : List C).flatMap fun a =>
    ([4,5,6] : List C).flatMap fun b =>
      ([5,6] : List C).map fun c =>
        ((Equiv.swap 3 a).trans (Equiv.swap 4 b)).trans (Equiv.swap 5 c)

def tailChoice (S : State) : Equiv.Perm C :=
  tailPerms.foldl (fun best p =>
    if (S.rename p).presentKey < (S.rename best).presentKey then p else best)
    (Equiv.refl C)

def State.tailRepresentative (S : State) : State := S.rename (tailChoice S)

def State.representative (S : State) : State := S.normalized.tailRepresentative

theorem representative_rename (S : State) :
    ∃ p : Equiv.Perm C, S.representative = S.rename p := by
  refine ⟨(normalizer S.b S.g S.c).trans (tailChoice S.normalized),?_⟩
  exact rename_rename S (normalizer S.b S.g S.c) (tailChoice S.normalized)

theorem representative_valid (S : State) (same : Bool) (dz dt : Nat)
    (h : S.Valid same dz dt) : S.representative.Valid same dz dt := by
  obtain ⟨p,hp⟩ := representative_rename S
  rw [hp]
  exact (rename_valid S p same dz dt).2 h

/-- It suffices to certify coverage after head normalization, with no
assumption about the numerical rank or uniqueness of representatives. -/
theorem chosen_representative_of_head (same : Bool) (dz dt : Nat)
    (chosen : State → Prop)
    (cover : ∀ S : State, S.Valid same dz dt → S.Head → chosen S.tailRepresentative) :
    ∀ S : State, S.Valid same dz dt → chosen S.representative := by
  intro S h
  exact cover S.normalized (normalized_valid h) (normalized_head h)

end Main7A2.NearOrbit
