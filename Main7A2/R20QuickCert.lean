import Main7A2.NearOrbitCertChecker
open Main7 Finset
namespace Main7A2.NearOrbit

/-- A cheap necessary predicate. Supplied saturated sets are checked
separately, once per row. It is enough to overapproximate real blocks. -/
def quickBlock (S : State) (same : Bool) (a b : C) (r : I)
    (closed : List (Finset I)) (K : Finset I) : Prop :=
  r ∈ K ∧
  (∀ e ∈ S.edges same, (e.2.2 = a ∨ e.2.2 = b) →
    (e.1 ∈ K ↔ e.2.1 ∈ K)) ∧
  (((a = S.b ∧ b ≠ S.b ∧ b ≠ S.g) ∨
    (b = S.b ∧ a ≠ S.b ∧ a ≠ S.g)) → (0 ∈ K ↔ 1 ∈ K)) ∧
  ((a ∈ S.Z ∧ b = S.g) → (zIndex same ∈ K ↔ (if a = S.b then 1 else 0 : I) ∈ K)) ∧
  ((b ∈ S.Z ∧ a = S.g) → (zIndex same ∈ K ↔ (if b = S.b then 1 else 0 : I) ∈ K)) ∧
  (K.filter (S.endpt same a b)).card ≤ 2 ∧
  (∀ Q ∈ closed, (∃ i ∈ K, i ∈ Q) → K ⊆ Q)

instance (S : State) (same : Bool) (a b : C) (r : I)
    (closed : List (Finset I)) (K : Finset I) :
    Decidable (quickBlock S same a b r closed K) := by
  unfold quickBlock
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
            · infer_instance

theorem endpoint_card_of_admissible (S : State) (same : Bool) (a b : C) (r : I)
    (K : Finset I) (h : S.Admissible same a b r K) :
    (K.filter (S.endpt same a b)).card ≤ 2 := by
  classical
  let T := K.filter (S.endpt same a b)
  by_contra hn
  change ¬ T.card ≤ 2 at hn
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset I).card < T.card by simp; omega)
  have hji' : j ≠ i := fun e => hji (Finset.mem_singleton.mpr e)
  obtain ⟨l,hl,hli⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,j} : Finset I).card < T.card by simp [hji'.symm]; omega)
  have hil : i ≠ l := fun e => hli (by simp [← e])
  have hjl : j ≠ l := fun e => hli (by simp [← e])
  obtain ⟨hiK,hiE⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjK,hjE⟩ := Finset.mem_filter.mp hj
  obtain ⟨hlK,hlE⟩ := Finset.mem_filter.mp hl
  exact h.2.2.2.2.2.2.1 i hiK j hjK l hlK hji'.symm hil hjl hiE hjE hlE

theorem quickBlock_of_admissible (S : State) (same : Bool) (a b : C) (r : I)
    (closed : List (Finset I)) (K : Finset I)
    (hs : ∀ Q ∈ closed, Q ⊆ active same ∧ S.saturated same a b Q)
    (h : S.Admissible same a b r K) :
    quickBlock S same a b r closed K := by
  have hc := endpoint_card_of_admissible S same a b r K h
  obtain ⟨_,hr,he,hroot,hstem,_,_,hclosed⟩ := h
  refine ⟨hr,?_,?_,?_,?_,hc,?_⟩
  · intro e hm hc
    exact he e.1 e.2.1 e.2.2 (Or.inl (by simpa using hm)) hc
  · intro hh
    rcases hh with ⟨ha,hb,hbg⟩ | ⟨hb,ha,hag⟩
    · exact hroot b hb hbg (Or.inr ⟨ha,rfl⟩)
    · exact hroot a ha hag (Or.inl ⟨rfl,hb⟩)
  · rintro ⟨ha,hb⟩
    exact hstem a ha (Or.inl ⟨rfl,hb⟩)
  · rintro ⟨hb,ha⟩
    exact hstem b hb (Or.inr ⟨ha,rfl⟩)
  · intro Q hQ hI
    exact hclosed Q (hs Q hQ).1 (hs Q hQ).2 hI

def quickRow (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I)) : Prop :=
  r.a ≠ r.b ∧ r.pivot ∈ active same ∧
  (∀ Q ∈ closed, Q ⊆ active same ∧ r.state.saturated same r.a r.b Q) ∧
  ∀ K ∈ (active same).powerset,
    quickBlock r.state same r.a r.b r.pivot closed K →
    r.state.rootOK same r.a r.b K →
    (r.state.swap same r.a r.b K).Valid same dz dt →
    certRank rows (r.state.swap same r.a r.b K).fastRepresentative <
      certRank rows r.state

instance (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I)) :
    Decidable (quickRow rows same dz dt r closed) := by
  unfold quickRow
  infer_instance

theorem certRowOK_of_quickRow (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I))
    (h : quickRow rows same dz dt r closed) :
    certRowOK rows same dz dt r := by
  obtain ⟨ha,hp,hs,hw⟩ := h
  refine ⟨ha,hp,?_⟩
  intro K hK hA hR hV
  exact hw K hK (quickBlock_of_admissible r.state same r.a r.b r.pivot closed K hs hA) hR hV

end Main7A2.NearOrbit
