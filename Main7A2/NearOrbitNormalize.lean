import Main7A2.NearOrbitRename

open Main7 Finset
namespace Main7A2.NearOrbit

def normalizer (b g c : C) : Equiv.Perm C :=
  let p := Equiv.swap b 0
  let q := Equiv.swap (p g) 1
  let r := Equiv.swap (q (p c)) 2
  (p.trans q).trans r

theorem normalizer_head (b g c : C) (hbg : b ≠ g) (hbc : b ≠ c) (hgc : g ≠ c) :
    normalizer b g c b = 0 ∧ normalizer b g c g = 1 ∧ normalizer b g c c = 2 := by
  let p := Equiv.swap b (0 : C)
  let q := Equiv.swap (p g) (1 : C)
  let r := Equiv.swap (q (p c)) (2 : C)
  have hb : p b = 0 := by simp [p]
  have hg0 : p g ≠ 0 := by
    intro h; exact hbg (p.injective (hb.trans h.symm))
  have hq0 : q 0 = 0 := by
    exact Equiv.swap_apply_of_ne_of_ne hg0.symm (by decide)
  have hqg : q (p g) = 1 := by simp [q]
  have hc0 : q (p c) ≠ 0 := by
    intro h
    exact hbc (p.injective (q.injective (by rw [hb,hq0,h])))
  have hc1 : q (p c) ≠ 1 := by
    intro h
    exact hgc (p.injective (q.injective (hqg.trans h.symm)))
  have hr0 : r 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne hc0.symm (by decide)
  have hr1 : r 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne hc1.symm (by decide)
  have hrc : r (q (p c)) = 2 := by simp [r]
  change r (q (p b)) = 0 ∧ r (q (p g)) = 1 ∧ r (q (p c)) = 2
  rw [hb,hq0,hr0,hqg,hr1,hrc]
  exact ⟨rfl,rfl,rfl⟩

def State.normalized (S : State) : State := S.rename (normalizer S.b S.g S.c)

def State.Head (S : State) : Prop := S.b = 0 ∧ S.g = 1 ∧ S.c = 2

theorem normalized_head {S : State} {same : Bool} {dz dt : ℕ}
    (h : S.Valid same dz dt) : S.normalized.Head :=
  normalizer_head S.b S.g S.c h.1 h.2.1 h.2.2.1

theorem normalized_valid {S : State} {same : Bool} {dz dt : ℕ}
    (h : S.Valid same dz dt) : S.normalized.Valid same dz dt :=
  (rename_valid S _ same dz dt).2 h

theorem rename_rename (S : State) (p q : Equiv.Perm C) :
    (S.rename p).rename q = S.rename (p.trans q) := by
  apply state_eq_of_fields <;> try rfl
  · change (S.Z.map p.toEmbedding).map q.toEmbedding = S.Z.map (p.trans q).toEmbedding
    ext a
    obtain ⟨a,rfl⟩ := (p.trans q).surjective a
    change q (p a) ∈ (S.Z.map p.toEmbedding).map q.toEmbedding ↔ (p.trans q) a ∈ S.Z.map (p.trans q).toEmbedding
    rw [mem_renameSet,mem_renameSet,mem_renameSet]
  · change (S.T.map p.toEmbedding).map q.toEmbedding = S.T.map (p.trans q).toEmbedding
    ext a
    obtain ⟨a,rfl⟩ := (p.trans q).surjective a
    change q (p a) ∈ (S.T.map p.toEmbedding).map q.toEmbedding ↔ (p.trans q) a ∈ S.T.map (p.trans q).toEmbedding
    rw [mem_renameSet,mem_renameSet,mem_renameSet]

/-- A certificate can be checked only on the normalized head. The real
family is enlarged by honest global colour permutations before minimizing.
No invariance of the numerical rank is required. -/
theorem noOrbit_of_normalized_rank (same : Bool) (dz dt : ℕ) (rank : State → ℕ)
    (witness : ∀ S : State, S.Valid same dz dt → S.Head →
      ∃ a b : C, a ≠ b ∧ ∃ r ∈ active same,
        ∀ K, S.Admissible same a b r K → S.rootOK same a b K →
          (S.swap same a b K).Valid same dz dt →
          rank (S.swap same a b K).normalized < rank S) :
    NoOrbit same dz dt := by
  classical
  intro X hv hs
  let Y : Set State := {U | ∃ S ∈ X, ∃ p : Equiv.Perm C, U = S.rename p ∧ U.Head}
  have descend (n : ℕ) : ∀ U ∈ Y, rank U = n → False := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU he
      obtain ⟨S,hS,p,hUS,hhead⟩ := hU
      subst U
      have hV := (rename_valid S p same dz dt).2 (hv S hS)
      obtain ⟨a,b,hab,r,hr,hw⟩ := witness (S.rename p) hV hhead
      let a' := p.symm a
      let b' := p.symm b
      have ha : p a' = a := p.apply_symm_apply a
      have hb : p b' = b := p.apply_symm_apply b
      have hab' : a' ≠ b' := by intro h; exact hab (ha.symm.trans ((congrArg p h).trans hb))
      obtain ⟨K,hK,hroot,hmem⟩ := hs S hS a' b' hab' r hr
      have hK' := (rename_admissible S p same a' b' r K).2 hK
      have hroot' := (rename_rootOK S p same a' b' K).2 hroot
      have hswap := rename_swap S p same a' b' K
      rw [ha,hb] at hK' hroot' hswap
      have hV' : ((S.rename p).swap same a b K).Valid same dz dt := by
        rw [hswap]
        exact (rename_valid _ p same dz dt).2 (hv _ hmem)
      have hlt := hw K hK' hroot' hV'
      let W := ((S.rename p).swap same a b K).normalized
      have hYW : W ∈ Y := by
        refine ⟨S.swap same a' b' K,hmem,p.trans (normalizer
          ((S.rename p).swap same a b K).b ((S.rename p).swap same a b K).g
          ((S.rename p).swap same a b K).c),?_,normalized_head hV'⟩
        dsimp only [W,State.normalized]
        rw [← rename_rename,hswap]
      exact ih _ (he ▸ hlt) W hYW rfl
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have hY : S.normalized ∈ Y :=
    ⟨S,hS,normalizer S.b S.g S.c,rfl,normalized_head (hv S hS)⟩
  exact descend _ _ hY rfl

end Main7A2.NearOrbit
