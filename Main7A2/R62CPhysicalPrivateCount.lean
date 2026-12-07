import Main7A2.R62CPhysicalFrequencyRepair
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Partition the actual physical rows, not an artificial combined
private row. The count identity also covers equal private colours. -/
theorem r62c_physical_private_count {Y : Finset V} {p q : V}
    (hp : p ∉ Y) (hq : q ∉ Y) (hpq : p ≠ q)
    (L : ↥(insert p (insert q Y)) → Finset (Fin 7)) (c : Fin 7) :
    let D := insert p (insert q Y)
    let ip : ↥D := ⟨p,by simp [D]⟩
    let iq : ↥D := ⟨q,by simp [D]⟩
    let inc : ↥Y → ↥D := fun i => ⟨i,mem_insert_of_mem (mem_insert_of_mem i.property)⟩
    (RowOrientation.occurs L c).card =
      (RowOrientation.occurs (fun i => L (inc i)) c).card +
      (if c ∈ L ip then 1 else 0) + (if c ∈ L iq then 1 else 0) := by
  classical
  dsimp only
  let D := insert p (insert q Y)
  let ip : ↥D := ⟨p,by simp [D]⟩
  let iq : ↥D := ⟨q,by simp [D]⟩
  let inc : ↥Y ↪ ↥D := ⟨fun i => ⟨i,mem_insert_of_mem (mem_insert_of_mem i.property)⟩,
    fun i j h => Subtype.ext (show (i : V) = (j : V) from congrArg (fun z : ↥D => (z : V)) h)⟩
  let A := (RowOrientation.occurs (fun i => L (inc i)) c).map inc
  let P : Finset ↥D := if c ∈ L ip then {ip} else ∅
  let Q : Finset ↥D := if c ∈ L iq then {iq} else ∅
  have he : RowOrientation.occurs L c = A ∪ P ∪ Q := by
    ext i
    simp only [RowOrientation.occurs,mem_filter,mem_univ,true_and,mem_union,A,mem_map]
    constructor
    · intro hi
      by_cases hip : (i : V) = p
      · have h : i = ip := Subtype.ext hip
        subst i
        exact .inl (.inr (by simp [P,hi]))
      · by_cases hiq : (i : V) = q
        · have h : i = iq := Subtype.ext hiq
          subst i
          exact .inr (by simp [Q,hi])
        · have hY : (i : V) ∈ Y := by
            have h := i.property
            change (i : V) ∈ insert p (insert q Y) at h
            exact (mem_insert.mp ((mem_insert.mp h).resolve_left hip)).resolve_left hiq
          let j : ↥Y := ⟨i,hY⟩
          have hj : inc j = i := Subtype.ext rfl
          exact .inl (.inl ⟨j,hj.symm ▸ hi,hj⟩)
    · rintro ((⟨j,hj,rfl⟩ | hj) | hj)
      · exact hj
      · by_cases h : c ∈ L ip
        · have he : i = ip := by simpa [P,h] using hj
          exact he.symm ▸ h
        · simp [P,h] at hj
      · by_cases h : c ∈ L iq
        · have he : i = iq := by simpa [Q,h] using hj
          exact he.symm ▸ h
        · simp [Q,h] at hj
  have hnP : ip ∉ A := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    have he : (j : V) = p := congrArg (fun z : ↥D => (z : V)) hj
    exact hp (he ▸ j.property)
  have hnQ : iq ∉ A := by
    intro h
    obtain ⟨j,_,hj⟩ := mem_map.mp h
    have he : (j : V) = q := congrArg (fun z : ↥D => (z : V)) hj
    exact hq (he ▸ j.property)
  have hpq' : ip ≠ iq := fun h => hpq (congrArg Subtype.val h)
  have hAP : Disjoint A P := by
    apply disjoint_left.mpr
    intro i hi hj
    by_cases h : c ∈ L ip
    · have he : i = ip := by simpa [P,h] using hj
      exact hnP (he ▸ hi)
    · simp [P,h] at hj
  have hAQ : Disjoint (A ∪ P) Q := by
    apply disjoint_left.mpr
    intro i hi hj
    by_cases h : c ∈ L iq
    · have he : i = iq := by simpa [Q,h] using hj
      subst i
      rcases mem_union.mp hi with hi | hi
      · exact hnQ hi
      · by_cases hh : c ∈ L ip
        · exact hpq'.symm (by simpa [P,hh] using hi)
        · simp [P,hh] at hi
    · simp [Q,h] at hj
  rw [he,card_union_of_disjoint hAQ,card_union_of_disjoint hAP]
  have hA : A.card = (RowOrientation.occurs (fun i => L (inc i)) c).card := card_map inc
  have hP : P.card = if c ∈ L ip then 1 else 0 := by by_cases h : c ∈ L ip <;> simp [P,h]
  have hQ : Q.card = if c ∈ L iq then 1 else 0 := by by_cases h : c ∈ L iq <;> simp [Q,h]
  rw [hA,hP,hQ]
  rfl

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_physical_private_count
