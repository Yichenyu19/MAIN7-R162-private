import Main7A2.R39CSixFourPrepared
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}
theorem r39c_six_y_missing_avoiding (R : SixFourRoot G x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (S : Finset (Fin 7)) (hS : S.card ≤ 1) :
    ∃ p, φ.Missing y p ∧ p ∉ S := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (φ.retainedMissing univ y).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem r39c_six_low_missing_avoiding (R : SixFourRoot G x y)
    {z : V} (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (S : Finset (Fin 7)) (hS : S.card ≤ 1) :
    ∃ p, φ.Missing z p ∧ p ∉ S := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (φ.retainedMissing univ z).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

/-- Make the low endpoint miss the first root-missing colour while
keeping a prescribed common leg and an arbitrary five-side colour.
All other root-star edges and both root palettes are unchanged. -/
theorem r39c_six_prepare_a (hc : SevenCritical G) (R : SixFourRoot G x y)
    {z : V} (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c k : Fin 7}
    (P : QuarticPalette φ a b c) (hk : φ.Missing y k) (hzc : ¬ φ.Missing z c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      (∀ p, ψ.Missing x p ↔ φ.Missing x p) ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
      (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
        φ.colour e = c ∨ φ.colour e = k → ψ.colour e = φ.colour e) ∧
      ψ.Missing z a := by
  classical
  by_cases hza : φ.Missing z a
  · exact ⟨φ,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl,hza⟩
  have swap_finish (ρ : ProperEdgeColouring (FanRoot G x y) 7)
      (hx : ∀ p, ρ.Missing x p ↔ φ.Missing x p)
      (hy : ∀ p, ρ.Missing y p ↔ φ.Missing y p)
      (hs : ∀ {v : V} (e : (FanRoot G x y).Adj y v), ρ.colour e = φ.colour e)
      (hkeep : ∀ {v w : V} (e : (FanRoot G x y).Adj v w),
        φ.colour e = c ∨ φ.colour e = k → ρ.colour e = φ.colour e)
      {p : Fin 7} (hpy : ρ.Missing y p) (hpz : ρ.Missing z p) (hpk : p ≠ k) :
      ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
        (∀ p, ψ.Missing x p ↔ φ.Missing x p) ∧
        (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
        (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
        (∀ {v w : V} (e : (FanRoot G x y).Adj v w),
          φ.colour e = c ∨ φ.colour e = k → ψ.colour e = φ.colour e) ∧
        ψ.Missing z a := by
    have P' := P.transfer hx hy
    have hpc := (P'.missing_y_ne hc hpy).2.2
    have hka := (P.missing_y_ne hc hk).1
    obtain ⟨ψ,hx',hy',hs',he',_,hza',_⟩ :=
      quartic_exterior_swap hc R.edge hxz.symm hyz.symm ρ P'.ax hpy (.inr hpz)
    refine ⟨ψ,fun q => (hx' q).trans (hx q),fun q => (hy' q).trans (hy q),
      fun e => (hs' e).trans (hs e),?_,hza'.2 hpz⟩
    intro v w e he
    have h := hkeep e he
    rw [← h]
    apply he' e
    · rw [h]; exact he.elim (fun hh => hh ▸ P.ca) (fun hh => hh ▸ hka)
    · rw [h]; exact he.elim (fun hh => hh ▸ hpc.symm) (fun hh => hh ▸ hpk.symm)
  by_cases h : ∃ p, φ.Missing y p ∧ φ.Missing z p ∧ p ≠ k
  · obtain ⟨p,hpy,hpz,hpk⟩ := h
    exact swap_finish φ (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => rfl) (fun _ _ => rfl) hpy hpz hpk
  obtain ⟨m,hmz,hmk⟩ := r39c_six_low_missing_avoiding R hxz hyz hz φ {k} (by simp)
  have hmk' : m ≠ k := by simpa using hmk
  have hmc : m ≠ c := fun he => hzc (he ▸ hmz)
  have hmx : φ.Missing x m :=
    (R.coverage hc φ P.common hmc).resolve_right (fun hm => h ⟨m,hm,hmz,hmk'⟩)
  obtain ⟨p,hpy,hpn⟩ := r39c_six_y_missing_avoiding R φ {k} (by simp)
  have hpk : p ≠ k := by simpa using hpn
  obtain ⟨ρ,hx,hy,hs,he,_,_,hpz⟩ :=
    quartic_exterior_swap hc R.edge hxz.symm hyz.symm φ hmx hpy (.inl hmz)
  have hpc := (P.missing_y_ne hc hpy).2.2
  have hkm : k ≠ m := fun he => hc.no_seven_colour ⟨φ.restoreEdge m hmx (he ▸ hk)⟩
  apply swap_finish ρ hx hy hs ?_ ((hy p).2 hpy) (hpz.2 hmz) hpk
  intro v w e h
  apply he e
  · exact h.elim (fun hh => hh ▸ hmc.symm) (fun hh => hh ▸ hkm)
  · exact h.elim (fun hh => hh ▸ hpc.symm) (fun hh => hh ▸ hpk.symm)


/-- Prepare a vacancy in the four-side missing palette without
losing the first six-side vacancy or changing common-colour legs. -/
theorem r39c_six_prepare_a_y (hc : SevenCritical G) (R : SixFourRoot G x y)
    {z : V} (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (P : QuarticPalette φ a b c) (hzc : ¬ φ.Missing z c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      QuarticPalette ψ a b c ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
      (∀ {u v : V} (e : (FanRoot G x y).Adj u v),
        φ.colour e = c → ψ.colour e = c) ∧
      ψ.Missing z a ∧ ∃ p, ψ.Missing y p ∧ ψ.Missing z p := by
  classical
  obtain ⟨k,hk,_⟩ := r39c_six_y_missing_avoiding R φ ∅ (by simp)
  obtain ⟨ρ,hx,hy,hs,he,hza⟩ := r39c_six_prepare_a hc R hxz hyz hz φ P hk hzc
  have P' := P.transfer hx hy
  have hkeep {u v : V} (e : (FanRoot G x y).Adj u v) (h : φ.colour e = c) :
      ρ.colour e = c := (he e (.inl h)).trans h
  by_cases h : ∃ p, ρ.Missing y p ∧ ρ.Missing z p
  · exact ⟨ρ,P',hy,hs,hkeep,hza,h⟩
  have hzc' : ¬ ρ.Missing z c := by
    intro hm
    have hφ := φ.exists_colour_of_not_missing hzc
    obtain ⟨w,g,hg⟩ := hφ
    exact hm g (hkeep g hg)
  obtain ⟨m,hmz,hmn⟩ := r39c_six_low_missing_avoiding R hxz hyz hz ρ {a} (by simp)
  have hmc : m ≠ c := fun he => hzc' (he ▸ hmz)
  have hmx : ρ.Missing x m :=
    (R.coverage hc ρ P'.common hmc).resolve_right (fun hm => h ⟨m,hm,hmz⟩)
  have hma : m ≠ a := by simpa using hmn
  obtain ⟨p,hp,_⟩ := r39c_six_y_missing_avoiding R ρ ∅ (by simp)
  obtain ⟨ψ,hx',hy',hs',he',hm',_,hpz⟩ :=
    quartic_exterior_swap hc R.edge hxz.symm hyz.symm ρ hmx hp (.inl hmz)
  obtain ⟨hpa,hpb,hpc⟩ := P'.missing_y_ne hc hp
  refine ⟨ψ,P'.transfer hx' hy',fun q => (hy' q).trans (hy q),
    fun e => (hs' e).trans (hs e),?_,hm' hma.symm hpa.symm hza,
    p,(hy' p).2 hp,hpz.2 hmz⟩
  intro u v e h
  have hc' := hkeep e h
  exact (he' e (hc'.trans_ne hmc.symm) (hc'.trans_ne hpc.symm)).trans hc'


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r39c_six_prepare_a_y
