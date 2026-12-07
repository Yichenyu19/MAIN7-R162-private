import Main7A2.NearOrbitGateway
open Main7 Finset
namespace Main7A2.NearOrbit

def State.rename (S : State) (p : Equiv.Perm C) : State :=
  ⟨p S.b,p S.g,p S.c,p S.m,p S.l,S.Z.map p.toEmbedding,S.T.map p.toEmbedding⟩

theorem mem_renameSet (p : Equiv.Perm C) (A : Finset C) (q : C) :
    p q ∈ A.map p.toEmbedding ↔ q ∈ A := by simp

theorem rename_valid (S : State) (p : Equiv.Perm C) (same : Bool) (dz dt : ℕ) :
    (S.rename p).Valid same dz dt ↔ S.Valid same dz dt := by
  simp [State.Valid, State.rename, Finset.map_inj]

theorem rename_missing (S : State) (p : Equiv.Perm C) (same : Bool) (i : I) (q : C) :
    (S.rename p).missing same i (p q) ↔ S.missing same i q := by
  unfold State.missing
  by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
    by_cases hz : i = zIndex same <;> by_cases h4 : i = 4 <;>
    simp [h0,h1,hz,h4,State.rename]

theorem rename_edge (S : State) (p : Equiv.Perm C) (same : Bool) (i j : I) (q : C) :
    (S.rename p).edge same i j (p q) ↔ S.edge same i j q := by
  simp [State.edge, State.edges, State.rename]

theorem rename_endpt (S : State) (p : Equiv.Perm C) (same : Bool) (a b : C) (i : I) :
    (S.rename p).endpt same (p a) (p b) i ↔ S.endpt same a b i := by
  simp only [State.endpt, rename_missing]

theorem rename_saturated (S : State) (p : Equiv.Perm C) (same : Bool) (a b : C)
    (U : Finset I) :
    (S.rename p).saturated same (p a) (p b) U ↔ S.saturated same a b U := by
  constructor
  · intro h i hi q hq
    have hh := h i hi (p q) (hq.imp (congrArg p) (congrArg p))
    simpa only [rename_missing,rename_edge] using hh
  · intro h i hi q hq
    obtain ⟨q,rfl⟩ := p.surjective q
    have hh := h i hi q (hq.imp (fun h => p.injective h) (fun h => p.injective h))
    simpa only [rename_missing,rename_edge] using hh

theorem rename_admissible (S : State) (p : Equiv.Perm C) (same : Bool) (a b : C)
    (r : I) (K : Finset I) :
    (S.rename p).Admissible same (p a) (p b) r K ↔ S.Admissible same a b r K := by
  simp only [State.Admissible]
  constructor
  · rintro ⟨hK,hr,he,hroot,hstem,hiso,hends,hsat⟩
    refine ⟨hK,hr,?_,?_,?_,?_,?_,?_⟩
    · intro i j q hq hcol
      exact he i j (p q) ((rename_edge S p same i j q).2 hq)
        (hcol.imp (congrArg p) (congrArg p))
    · intro q hqb hqg hh
      apply hroot (p q)
      · simpa [State.rename] using hqb
      · simpa [State.rename] using hqg
      · simpa [State.rename] using hh
    · intro q hq hh
      have h := hstem (p q) (by simpa [State.rename] using hq)
        (by simpa [State.rename] using hh)
      simpa [State.rename] using h
    · intro i hi ha hb j hj
      exact hiso i hi ((rename_missing S p same i a).2 ha)
        ((rename_missing S p same i b).2 hb) j hj
    · intro i hi j hj l hl hij hil hjl ei ej el
      exact hends i hi j hj l hl hij hil hjl ((rename_endpt S p same a b i).2 ei)
        ((rename_endpt S p same a b j).2 ej) ((rename_endpt S p same a b l).2 el)
    · intro U hU hsatU hI
      exact hsat U hU ((rename_saturated S p same a b U).2 hsatU) hI
  · rintro ⟨hK,hr,he,hroot,hstem,hiso,hends,hsat⟩
    refine ⟨hK,hr,?_,?_,?_,?_,?_,?_⟩
    · intro i j q hq hcol
      obtain ⟨q,rfl⟩ := p.surjective q
      exact he i j q ((rename_edge S p same i j q).1 hq)
        (hcol.imp (fun h => p.injective h) (fun h => p.injective h))
    · intro q hqb hqg hh
      obtain ⟨q,rfl⟩ := p.surjective q
      apply hroot q
      · simpa [State.rename] using hqb
      · simpa [State.rename] using hqg
      · simpa [State.rename] using hh
    · intro q hq hh
      obtain ⟨q,rfl⟩ := p.surjective q
      have h := hstem q (by simpa [State.rename] using hq)
        (by simpa [State.rename] using hh)
      simpa [State.rename] using h
    · intro i hi ha hb j hj
      exact hiso i hi ((rename_missing S p same i a).1 ha)
        ((rename_missing S p same i b).1 hb) j hj
    · intro i hi j hj l hl hij hil hjl ei ej el
      exact hends i hi j hj l hl hij hil hjl ((rename_endpt S p same a b i).1 ei)
        ((rename_endpt S p same a b j).1 ej) ((rename_endpt S p same a b l).1 el)
    · intro U hU hsatU hI
      exact hsat U hU ((rename_saturated S p same a b U).1 hsatU) hI

theorem moved_rename (p : Equiv.Perm C) (a b : C) (K : Finset I) (i : I) (q : C) :
    moved (p a) (p b) K i (p q) = p (moved a b K i q) := by
  by_cases h : i ∈ K
  · simp only [moved,h,ite_true]
    by_cases hqa : q = a
    · subst q; simp
    · by_cases hqb : q = b
      · subst q; simp
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hqa (p.injective e)) (fun e => hqb (p.injective e)),
          Equiv.swap_apply_of_ne_of_ne hqa hqb]
  · simp [moved,h]

theorem movedSet_rename (p : Equiv.Perm C) (a b : C) (K : Finset I) (i : I) (A : Finset C) :
    movedSet (p a) (p b) K i (A.map p.toEmbedding) =
      (movedSet a b K i A).map p.toEmbedding := by
  ext q
  obtain ⟨q,rfl⟩ := p.surjective q
  rw [mem_movedSet,moved_rename,mem_renameSet,mem_renameSet,mem_movedSet]

theorem rename_swap (S : State) (p : Equiv.Perm C) (same : Bool) (a b : C) (K : Finset I) :
    (S.rename p).swap same (p a) (p b) K = (S.swap same a b K).rename p := by
  simp only [State.rename,State.swap,moved_rename,movedSet_rename]

theorem rename_rootOK (S : State) (p : Equiv.Perm C) (same : Bool) (a b : C) (K : Finset I) :
    (S.rename p).rootOK same (p a) (p b) K ↔ S.rootOK same a b K := by
  unfold State.rootOK
  rw [rename_swap]
  simp only [State.rename,moved_rename]
  constructor
  · intro h
    apply Finset.map_injective p.toEmbedding
    simpa using h
  · intro h
    have hh := congrArg (Finset.map p.toEmbedding) h
    simpa using hh

end Main7A2.NearOrbit
