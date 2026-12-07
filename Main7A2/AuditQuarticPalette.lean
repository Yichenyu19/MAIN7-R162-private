import Main7A2.AuditQuarticMove
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

structure QuarticPalette (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (a b c : Fin 7) : Prop where
  ax : φ.Missing x a
  bx : φ.Missing x b
  ab : a ≠ b
  common : c ∈ commonPresent φ

namespace QuarticPalette
variable {φ : ProperEdgeColouring (FanRoot G x y) 7} {a b c : Fin 7}
variable (P : QuarticPalette φ a b c)
include P

theorem ca : c ≠ a := fun h => (mem_filter.mp P.common).2.1 (h.symm ▸ P.ax)
theorem cb : c ≠ b := fun h => (mem_filter.mp P.common).2.1 (h.symm ▸ P.bx)

theorem x_missing_eq (R : FourSixRoot G x y) :
    φ.retainedMissing univ x = {a,b} := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hcount
  symm
  apply eq_of_subset_of_card_le
  · intro m hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · simp [retainedMissing,P.ax]
    · simp [retainedMissing,P.bx]
  · rw [card_pair P.ab]; omega

theorem missing_x_cases (R : FourSixRoot G x y) {m : Fin 7}
    (hm : φ.Missing x m) : m = a ∨ m = b := by
  classical
  have h : m ∈ φ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,hm⟩
  rw [P.x_missing_eq R] at h
  simpa only [mem_insert,mem_singleton] using h

theorem colour_cases (hc : SevenCritical G) (R : FourSixRoot G x y)
    (m : Fin 7) : m = a ∨ m = b ∨ m = c ∨ φ.Missing y m := by
  classical
  by_cases hmc : m = c
  · exact .inr (.inr (.inl hmc))
  rcases R.coverage hc φ P.common hmc with h | h
  · rcases P.missing_x_cases R h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inr h))

theorem missing_y_ne (hc : SevenCritical G) {m : Fin 7}
    (hm : φ.Missing y m) : m ≠ a ∧ m ≠ b ∧ m ≠ c := by
  refine ⟨?_,?_,?_⟩
  · intro h; exact hc.no_seven_colour ⟨φ.restoreEdge a P.ax (h ▸ hm)⟩
  · intro h; exact hc.no_seven_colour ⟨φ.restoreEdge b P.bx (h ▸ hm)⟩
  · intro h; exact (mem_filter.mp P.common).2.2 (h ▸ hm)

omit [Fintype V] [DecidableRel G.Adj] in
theorem transfer {ψ : ProperEdgeColouring (FanRoot G x y) 7}
    (hx : ∀ p, ψ.Missing x p ↔ φ.Missing x p)
    (hy : ∀ p, ψ.Missing y p ↔ φ.Missing y p) :
    QuarticPalette ψ a b c := by
  exact ⟨(hx a).2 P.ax,(hx b).2 P.bx,P.ab,
    mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp P.common).2.1 ((hx c).1 h),
      fun h => (mem_filter.mp P.common).2.2 ((hy c).1 h)⟩⟩

end QuarticPalette

theorem quartic_y_missing_avoiding (R : FourSixRoot G x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (S : Finset (Fin 7)) (hS : S.card ≤ 3) :
    ∃ p, φ.Missing y p ∧ p ∉ S := by
  classical
  have hcount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (φ.retainedMissing univ y).card by omega)
  exact ⟨p,(mem_filter.mp hp).2,hn⟩

theorem quartic_low_missing_avoiding (R : FourSixRoot G x y)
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
theorem quartic_prepare_a (hc : SevenCritical G) (R : FourSixRoot G x y)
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
  obtain ⟨m,hmz,hmk⟩ := quartic_low_missing_avoiding R hxz hyz hz φ {k} (by simp)
  have hmk' : m ≠ k := by simpa using hmk
  have hmb : m = b := by
    rcases P.colour_cases hc R m with hm | hm | hm | hm
    · exact False.elim (hza (hm ▸ hmz))
    · exact hm
    · exact False.elim (hzc (hm ▸ hmz))
    · exact False.elim (h ⟨m,hm,hmz,hmk'⟩)
  obtain ⟨p,hpy,hpn⟩ := quartic_y_missing_avoiding R φ {k} (by simp)
  have hpk : p ≠ k := by simpa using hpn
  obtain ⟨ρ,hx,hy,hs,he,_,_,hpz⟩ :=
    quartic_exterior_swap hc R.edge hxz.symm hyz.symm φ P.bx hpy (.inl (hmb ▸ hmz))
  have hpc := (P.missing_y_ne hc hpy).2.2
  have hkb := (P.missing_y_ne hc hk).2.1
  apply swap_finish ρ hx hy hs ?_ ((hy p).2 hpy) (hpz.2 (hmb ▸ hmz)) hpk
  intro v w e h
  apply he e
  · exact h.elim (fun hh => hh ▸ P.cb) (fun hh => hh ▸ hkb)
  · exact h.elim (fun hh => hh ▸ hpc.symm) (fun hh => hh ▸ hpk.symm)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.QuarticPalette.x_missing_eq
#print axioms Main7A2.AuditSpecial.QuarticPalette.colour_cases
#print axioms Main7A2.AuditSpecial.quartic_y_missing_avoiding
#print axioms Main7A2.AuditSpecial.quartic_low_missing_avoiding
#print axioms Main7A2.AuditSpecial.quartic_prepare_a
