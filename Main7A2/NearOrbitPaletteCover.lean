import Main7A2.NearOrbitCertChecker
open Main7 Finset
namespace Main7A2.NearOrbit

/-- Existential representative cover: the selector used for the starting
state may differ from the selector used after a swap. Both are honest
global colour permutations. This permits cheaper palette-first coverage. -/
theorem noOrbit_of_cover_descent (same : Bool) (dz dt : ℕ)
    (chosen : State → Prop) (rank : State → Nat)
    (cover : ∀ S : State, S.Valid same dz dt → ∃ p : Equiv.Perm C, chosen (S.rename p))
    (step : ∀ S : State, S.Valid same dz dt → chosen S →
      ∃ a b : C, a ≠ b ∧ ∃ r ∈ active same,
        ∀ K, S.Admissible same a b r K → S.rootOK same a b K →
          (S.swap same a b K).Valid same dz dt →
          ∃ q : Equiv.Perm C, chosen ((S.swap same a b K).rename q) ∧
            rank ((S.swap same a b K).rename q) < rank S) :
    NoOrbit same dz dt := by
  classical
  intro X hv hs
  let Y : Set State := {U | ∃ S ∈ X, ∃ p : Equiv.Perm C, U = S.rename p ∧ chosen U}
  have descend (n : Nat) : ∀ U ∈ Y, rank U = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU he
      obtain ⟨S,hS,p,hUS,hchosen⟩ := hU
      subst U
      have hV := (rename_valid S p same dz dt).2 (hv S hS)
      obtain ⟨a,b,hab,r,hr,hw⟩ := step (S.rename p) hV hchosen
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
      obtain ⟨q,hq,hlt⟩ := hw K hK' hroot' hV'
      let W := ((S.rename p).swap same a b K).rename q
      have hYW : W ∈ Y := by
        refine ⟨S.swap same a' b' K,hmem,p.trans q,?_,hq⟩
        dsimp only [W]
        rw [← rename_rename,hswap]
      exact ih _ (he ▸ hlt) W hYW rfl
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨p,hp⟩ := cover S (hv S hS)
  exact descend _ _ ⟨S,hS,p,rfl,hp⟩ rfl

abbrev PalettePair := Finset C × Finset C

/-- No m or l tail colour is fixed by the dummy state: this permutation
orders only the two palettes, and leaves the head fixed. -/
def palettePerm (Z T : Finset C) : Equiv.Perm C :=
  fastTailPerm (normalizedState 0 1 Z T)

def paletteCovered (pairs : List PalettePair) (Z T : Finset C) : Prop :=
  let p := palettePerm Z T
  p 0 = 0 ∧ p 1 = 1 ∧ p 2 = 2 ∧
    ∃ Q ∈ pairs, Q.1 = Z.map p.toEmbedding ∧ Q.2 = T.map p.toEmbedding

instance (pairs : List PalettePair) (Z T : Finset C) :
    Decidable (paletteCovered pairs Z T) := by
  unfold paletteCovered
  infer_instance

def certRowStrong (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) : Prop :=
  r.a ≠ r.b ∧ r.pivot ∈ active same ∧
  ∀ K ∈ (active same).powerset,
    r.state.Admissible same r.a r.b r.pivot K →
    r.state.rootOK same r.a r.b K →
    (r.state.swap same r.a r.b K).Valid same dz dt →
    certChosen rows (r.state.swap same r.a r.b K).fastRepresentative ∧
    certRank rows (r.state.swap same r.a r.b K).fastRepresentative < certRank rows r.state

instance (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) :
    Decidable (certRowStrong rows same dz dt r) := by
  unfold certRowStrong
  infer_instance

def certCheckStrong (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) : Bool :=
  decide (certRowStrong rows same dz dt r)

theorem head_rename_fixed (W : State) (p : Equiv.Perm C)
    (h : W.Head) (h0 : p 0 = 0) (h1 : p 1 = 1) (h2 : p 2 = 2) :
    (W.rename p).Head := by
  exact ⟨(congrArg p h.1).trans h0,(congrArg p h.2.1).trans h1,
    (congrArg p h.2.2).trans h2⟩

theorem palette_cover_aux (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (W : State) (p : Equiv.Perm C) (Q : PalettePair)
    (hv : W.Valid same dz dt) (hh : W.Head)
    (h0 : p 0 = 0) (h1 : p 1 = 1) (h2 : p 2 = 2)
    (eZ : Q.1 = W.Z.map p.toEmbedding) (eT : Q.2 = W.T.map p.toEmbedding)
    (hc : certCoverZT rows same dz dt Q.1 Q.2) :
    certChosen rows (W.rename p).fastTailRepresentative := by
  let U := W.rename p
  have hu : U.Valid same dz dt := (rename_valid W p same dz dt).2 hv
  have hH : U.Head := head_rename_fixed W p hh h0 h1 h2
  have hZ : U.Z = Q.1 := eZ.symm
  have hT : U.T = Q.2 := eT.symm
  have he : U = normalizedState U.m U.l Q.1 Q.2 :=
    (eq_normalizedState_of_head U hH).trans
      (congrArg₂ (normalizedState U.m U.l) hZ hT)
  have hu' : (normalizedState U.m U.l Q.1 Q.2).Valid same dz dt :=
    (congrArg (fun S => S.Valid same dz dt) he) ▸ hu
  have h := hc U.m U.l hu'
  exact (congrArg (fun S => certChosen rows S.fastTailRepresentative) he).symm ▸ h

theorem exists_chosen_of_tail_cover (rows : List CertRow) (S W : State)
    (p0 p1 : Equiv.Perm C) (hW : W = (S.rename p0).rename p1)
    (h : certChosen rows W.fastTailRepresentative) :
    ∃ p : Equiv.Perm C, certChosen rows (S.rename p) := by
  refine ⟨(p0.trans p1).trans (fastTailPerm W),?_⟩
  have hEq : S.rename (p0.trans p1) = W :=
    (rename_rename S p0 p1).symm.trans hW.symm
  have he : S.rename ((p0.trans p1).trans (fastTailPerm W)) = W.fastTailRepresentative :=
    (rename_rename S (p0.trans p1) (fastTailPerm W)).symm.trans
      (congrArg (fun T : State => T.rename (fastTailPerm W)) hEq)
  exact (congrArg (certChosen rows) he).symm ▸ h

/- Factor the exhaustive cover into two small checks. The first
relabelling compresses palette pairs without considering the path
colours. The second covers all path colours on the compressed palettes.
The successor checker verifies actual chosen membership as well as rank. -/
attribute [local irreducible] palettePerm fastTailPerm normalizer

set_option maxHeartbeats 4000000 in
theorem noOrbit_of_palette_checked_rows (rows : List CertRow) (pairs : List PalettePair)
    (same : Bool) (dz dt : Nat)
    (hrows : ∀ r ∈ rows, certRowStrong rows same dz dt r)
    (hpals : ∀ Z T : Finset C, Z.card + dz = 7 → T.card + dt = 7 →
      (1 : C) ∉ Z → (same = true → Z = T) → paletteCovered pairs Z T)
    (hcover : ∀ Q ∈ pairs, certCoverZT rows same dz dt Q.1 Q.2) :
    NoOrbit same dz dt := by
  apply noOrbit_of_cover_descent same dz dt (certChosen rows) (certRank rows)
  · intro S hv
    let W := S.normalized
    have hW : W.Valid same dz dt := normalized_valid hv
    have hH : W.Head := normalized_head hv
    have hW' := hW
    rcases hW' with ⟨_,_,_,_,_,hz,_,hZ,hT,hSame⟩
    have hs : (1 : C) ∉ W.Z := by simpa [hH.2.1] using hz
    obtain ⟨h0,h1,h2,Q,hQ,eZ,eT⟩ := hpals W.Z W.T hZ hT hs (fun e => (hSame e).1)
    let p := palettePerm W.Z W.T
    let U := W.rename p
    change p 0 = 0 at h0
    change p 1 = 1 at h1
    change p 2 = 2 at h2
    change Q.1 = W.Z.map p.toEmbedding at eZ
    change Q.2 = W.T.map p.toEmbedding at eT
    have hchosen' : certChosen rows U.fastTailRepresentative :=
      palette_cover_aux rows same dz dt W p Q hW hH h0 h1 h2 eZ eT (hcover Q hQ)
    exact exists_chosen_of_tail_cover rows S U (normalizer S.b S.g S.c) p rfl hchosen'
  · intro S hv hS
    obtain ⟨r,hr,_,hf⟩ := hS
    have he := sameFields_eq hf
    obtain ⟨ha,hp,hw⟩ := hrows r hr
    refine ⟨r.a,r.b,ha,r.pivot,hp,?_⟩
    intro K hK hroot hnext
    rw [he] at hw
    have hc := hw K (Finset.mem_powerset.mpr hK.1) hK hroot hnext
    obtain ⟨q,hq⟩ := fastRepresentative_rename (S.swap same r.a r.b K)
    rw [hq] at hc
    exact ⟨q,hc.1,hc.2⟩

end Main7A2.NearOrbit
