import Main7A2.R20QuickCert
open Main7 Finset
namespace Main7A2.NearOrbit

/-- Strong version records that every legal successor belongs to the
certificate's exact state table, in addition to the strict rank decrease. -/
def quickStrongRow (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I)) : Prop :=
  r.a ≠ r.b ∧ r.pivot ∈ active same ∧
  (∀ Q ∈ closed, Q ⊆ active same ∧ r.state.saturated same r.a r.b Q) ∧
  ∀ K ∈ (active same).powerset,
    quickBlock r.state same r.a r.b r.pivot closed K →
    r.state.rootOK same r.a r.b K →
    (r.state.swap same r.a r.b K).Valid same dz dt →
    certChosen rows (r.state.swap same r.a r.b K).fastRepresentative ∧
    certRank rows (r.state.swap same r.a r.b K).fastRepresentative <
      certRank rows r.state

instance (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I)) :
    Decidable (quickStrongRow rows same dz dt r closed) := by
  unfold quickStrongRow
  infer_instance

def rowStrongSpec (rows : List CertRow) (same : Bool) (dz dt : Nat) (r : CertRow) : Prop :=
  r.a ≠ r.b ∧ r.pivot ∈ active same ∧
  ∀ K ∈ (active same).powerset,
    r.state.Admissible same r.a r.b r.pivot K →
    r.state.rootOK same r.a r.b K →
    (r.state.swap same r.a r.b K).Valid same dz dt →
    certChosen rows (r.state.swap same r.a r.b K).fastRepresentative ∧
    certRank rows (r.state.swap same r.a r.b K).fastRepresentative <
      certRank rows r.state

theorem rowStrongSpec_of_quick (rows : List CertRow) (same : Bool) (dz dt : Nat)
    (r : CertRow) (closed : List (Finset I))
    (h : quickStrongRow rows same dz dt r closed) :
    rowStrongSpec rows same dz dt r := by
  obtain ⟨ha,hp,hs,hw⟩ := h
  refine ⟨ha,hp,?_⟩
  intro K hK hA hR hV
  exact hw K hK (quickBlock_of_admissible r.state same r.a r.b r.pivot closed K hs hA) hR hV

def quickStrongCheck (allRows : List CertRow) (same : Bool) (dz dt : Nat)
    (p : CertRow × List (Finset I)) : Bool :=
  decide (quickStrongRow allRows same dz dt p.1 p.2)

/-- Zip is only an indexing convenience. Checking the lengths prevents
a truncated zip from silently dropping unchecked rows. -/
theorem quick_strong_zip_sound (allRows rows : List CertRow) (same : Bool) (dz dt : Nat)
    (closed : List (List (Finset I))) (hLen : rows.length ≤ closed.length)
    (hCheck : (rows.zip closed).all (quickStrongCheck allRows same dz dt) = true) :
    ∀ r ∈ rows, rowStrongSpec allRows same dz dt r := by
  induction rows generalizing closed with
  | nil => simp
  | cons r rs ih =>
    cases closed with
    | nil => simp at hLen
    | cons Q QS =>
      have hLen' : rs.length ≤ QS.length := by simpa using hLen
      have hh : quickStrongCheck allRows same dz dt (r,Q) = true ∧
          (rs.zip QS).all (quickStrongCheck allRows same dz dt) = true := by
        simpa only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] using hCheck
      intro x hx
      rcases List.mem_cons.mp hx with he | he
      · subst x
        exact rowStrongSpec_of_quick allRows same dz dt r Q (of_decide_eq_true hh.1)
      · exact ih QS hLen' hh.2 x he

end Main7A2.NearOrbit
