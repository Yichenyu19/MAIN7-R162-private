import Main7A2.NearOrbitAdmissible

open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditSpecial
namespace Main7A2.NearOrbit

theorem moved_involutive (a b : C) (K : Finset I) (i : I) (q : C) :
    moved a b K i (moved a b K i q) = q := by
  by_cases h : i ∈ K <;> simp [moved,h]

theorem moved_eq_iff (a b : C) (K : Finset I) (i : I) (q p : C) :
    moved a b K i q = p ↔ q = moved a b K i p := by
  constructor
  · intro h
    rw [← h,moved_involutive]
  · intro h
    rw [h,moved_involutive]

theorem mem_movedSet (a b : C) (K : Finset I) (i : I) (A : Finset C) (q : C) :
    q ∈ movedSet a b K i A ↔ moved a b K i q ∈ A := by
  by_cases h : i ∈ K
  · simp only [movedSet,moved,h,ite_true,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨r,hr,hq⟩
      rw [← hq]
      simpa using hr
    · intro hq
      exact ⟨Equiv.swap a b q,hq,by simp⟩
  · simp [movedSet,moved,h]

theorem state_eq_of_fields {S U : State}
    (hb : S.b = U.b) (hg : S.g = U.g) (hc : S.c = U.c)
    (hm : S.m = U.m) (hl : S.l = U.l) (hZ : S.Z = U.Z) (hT : S.T = U.T) :
    S = U := by
  cases S; cases U
  simp_all

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {same : Bool} {dz dt : ℕ}
namespace Frame
variable (F : Frame G same dz dt)

theorem swap_realizes (hc : SevenCritical G)
    {φ : ProperEdgeColouring F.graph 7} {S : State} (R : F.Realizes φ S)
    (a b : C) {r : I} (hr : r ∈ active same) :
    F.Realizes (φ.kempeSwap a b (F.v r)) (S.swap same a b (F.componentMask φ a b r)) ∧
      S.rootOK same a b (F.componentMask φ a b r) := by
  classical
  let ψ := φ.kempeSwap a b (F.v r)
  let K := F.componentMask φ a b r
  let W := S.swap same a b K
  have missing (i : I) (hi : i ∈ active same) (q : C) :
      ψ.Missing (F.v i) q ↔ φ.Missing (F.v i) (moved a b K i q) := by
    by_cases h : i ∈ K
    · have hR := ((F.mem_componentMask φ a b r i).1 h).2
      simpa [ψ,moved,h] using φ.missing_kempeSwap a b q (F.v r) (F.v i) hR
    · have hR : ¬ (φ.twoColour a b).Reachable (F.v r) (F.v i) :=
        fun hh => h ((F.mem_componentMask φ a b r i).2 ⟨hi,hh⟩)
      simpa [ψ,moved,h] using φ.missing_kempeSwap_of_not_reachable a b q
        (F.v r) (F.v i) hR
  have colour (i j : I) (hi : i ∈ active same) (e : F.graph.Adj (F.v i) (F.v j)) :
      ψ.colour e = moved a b K i (φ.colour e) := by
    by_cases h : i ∈ K
    · have hR := ((F.mem_componentMask φ a b r i).1 h).2
      simpa [ψ,moved,h] using φ.kempeSwap_colour_of_reachable a b e hR
    · have hR : ¬ (φ.twoColour a b).Reachable (F.v r) (F.v i) :=
        fun hh => h ((F.mem_componentMask φ a b r i).2 ⟨hi,hh⟩)
      simpa [ψ,moved,h] using φ.kempeSwap_colour_of_not_reachable a b e hR
  obtain ⟨U,RU⟩ := F.exists_realized hc ψ
  have hb : U.b = W.b := by
    have h := missing 1 (active_one same) U.b
    rw [R.missY] at h
    exact (moved_eq_iff a b K 1 U.b S.b).1 (h.1 ((RU.missY _).2 rfl))
  have hg : U.g = W.g := by
    have h := colour 1 (zIndex same) (active_one same) F.second
    rw [RU.colG,R.colG] at h
    exact h
  have hC : U.c = W.c := by
    have h := colour 1 2 (active_one same) F.first
    rw [RU.colC,R.colC] at h
    exact h
  have hM : U.m = W.m := by
    have h := colour 2 3 (active_two same) F.middle
    rw [RU.colM,R.colM] at h
    exact h
  have hL : U.l = W.l := by
    have h := colour 3 4 (active_three same) F.last
    rw [RU.colL,R.colL] at h
    exact h
  have hZ : U.Z = W.Z := by
    ext q
    rw [← RU.missZ q,missing _ (active_z same),R.missZ]
    exact (mem_movedSet a b K (zIndex same) S.Z q).symm
  have hT : U.T = W.T := by
    ext q
    rw [← RU.missT q,missing _ (active_four same),R.missT]
    exact (mem_movedSet a b K 4 S.T q).symm
  have hUW : U = W := state_eq_of_fields hb hg hC hM hL hZ hT
  have RW : F.Realizes ψ W := hUW ▸ RU
  refine ⟨RW,?_⟩
  change ({moved a b K 0 S.b,moved a b K 0 S.g} : Finset C) = {W.b,W.g}
  ext q
  have hh := missing 0 (active_zero same) q
  rw [RW.missX,R.missX] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton]
  have e1 := moved_eq_iff a b K 0 q S.b
  have e2 := moved_eq_iff a b K 0 q S.g
  tauto

/-- The physical part of the reduction is complete: all actual deleted
root colourings form a nonempty closed orbit with precisely the model
constraints. Only the finite certificate verification is external. -/
theorem impossible_of_noOrbit (F : Frame G same dz dt) (hc : SevenCritical G)
    (cert : NoOrbit same dz dt) : False := by
  classical
  let X : Set State := {S | ∃ φ : ProperEdgeColouring F.graph 7, F.Realizes φ S}
  have hvalid : ∀ S ∈ X, S.Valid same dz dt := by
    rintro S ⟨φ,R⟩
    exact F.realized_valid hc R
  have hstep : ∀ S ∈ X, ∀ a b : C, a ≠ b → ∀ r ∈ active same,
      ∃ K : Finset I, S.Admissible same a b r K ∧ S.rootOK same a b K ∧
        S.swap same a b K ∈ X := by
    rintro S ⟨φ,R⟩ a b hab r hr
    obtain ⟨R',hroot⟩ := F.swap_realizes hc R a b hr
    exact ⟨F.componentMask φ a b r,F.component_admissible hc R a b hr,
      hroot,⟨φ.kempeSwap a b (F.v r),R'⟩⟩
  have hempty := cert X hvalid hstep
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour F.root
  obtain ⟨S,R⟩ := F.exists_realized hc φ
  have hmem : S ∈ X := ⟨φ,R⟩
  rw [hempty] at hmem
  exact hmem

end Frame
end Main7A2.NearOrbit
