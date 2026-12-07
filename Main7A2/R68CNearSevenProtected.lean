import Main7A2.R68CNearSevenCommonLow
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Preserve the centre star, root palettes, all common edges
and all common vacancies under an exterior cross-root exchange. -/
def Protected (T U : Table G x y) : Prop :=
  U.gamma = T.gamma ∧
  (∀ a, U.col.Missing x a ↔ T.col.Missing x a) ∧
  (∀ a, U.col.Missing y a ↔ T.col.Missing y a) ∧
  (∀ {v : V} (f : (FanRoot G x y).Adj y v), U.col.colour f = T.col.colour f) ∧
  (∀ {v w : V} (f : (FanRoot G x y).Adj v w),
    T.col.colour f = T.gamma → U.col.colour f = T.gamma) ∧
  (∀ v, T.col.Missing v T.gamma → U.col.Missing v T.gamma)

omit R in
theorem protected_refl (T : Table G x y) : Protected T T :=
  ⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ h => h,fun _ h => h⟩

omit R in
theorem protected_trans {T U W : Table G x y} (h : Protected T U) (h' : Protected U W) :
    Protected T W := by
  refine ⟨h'.1.trans h.1,fun a => (h'.2.1 a).trans (h.2.1 a),
    fun a => (h'.2.2.1 a).trans (h.2.2.1 a),
    fun f => (h'.2.2.2.1 f).trans (h.2.2.2.1 f),?_,?_⟩
  · intro v w f hf
    exact (h'.2.2.2.2.1 f ((h.2.2.2.2.1 f hf).trans h.1.symm)).trans h.1
  · intro v hv
    exact h.1 ▸ h'.2.2.2.2.2 v (h.1.symm ▸ h.2.2.2.2.2 v hv)

theorem centre_vacancy (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) {a : Fin 7}
    (ha : a ≠ T.gamma) (ham : T.col.Missing t a) :
    ∃ (U : Table G x y) (m : Fin 7), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  rcases palette R hG T ha with hax | hay
  · have hcy := T.col.degree_add_fanMissing R.edge y
    simp [R.dy] at hcy
    obtain ⟨m,hm⟩ := card_pos.mp
      (show 0 < (T.col.retainedMissing univ y).card by omega)
    have hmy := (mem_filter.mp hm).2
    have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
    obtain ⟨ψ,hx,hy,hstar,hkeep,hmiss,_,hz⟩ :=
      r46c_generic_exterior_swap hG R.edge htx hty T.col hax hmy (.inl ham)
    let U : Table G x y := ⟨ψ,T.gamma,fun h => T.px ((hx _).1 h),
      fun h => T.py ((hy _).1 h)⟩
    refine ⟨U,m,⟨rfl,hx,hy,hstar,?_,?_⟩,(hy _).2 hmy,hz.2 ham⟩
    · intro v w f hf
      exact (hkeep f (hf.trans_ne ha.symm) (hf.trans_ne hmg.symm)).trans hf
    · intro v hv
      exact hmiss ha.symm hmg.symm hv
  · exact ⟨T,a,protected_refl T,hay,ham⟩

/-- A remote low vertex presenting the common colour can always
be made to miss a centre-missing colour, preserving the common
colour and the physical centre star. -/
theorem centre_vacancy_low (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 5) :
    ∃ (U : Table G x y) (m : Fin 7), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  have hcnt := T.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.gamma}:Finset (Fin 7)).card < (T.col.retainedMissing univ t).card by simp; omega)
  exact centre_vacancy R hG T htx hty (fun h => han (by simp [h])) (mem_filter.mp ha).2

/-- The protected common/centre-colour exchange from a remote
endpoint avoids a nonfull retained stem and the centre. -/
theorem common_swap_protected (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 t : V} (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hty : t ≠ y) (htz : t ≠ z0)
    (f0 : (FanRoot G x y).Adj y z0) (hf0 : T.col.colour f0 ≠ T.gamma)
    (h0 : T.col.Missing z0 T.gamma) {m : Fin 7}
    (hmy : T.col.Missing y m) (hmt : T.col.Missing t m)
    (hgt : ¬ T.col.Missing t T.gamma) :
    ∃ U : Table G x y,
      U.gamma = T.gamma ∧ U.col.Missing t T.gamma ∧
      (∀ {v : V} (f : (FanRoot G x y).Adj y v), U.col.colour f = T.col.colour f) ∧
      (∀ {v w : V} (g : (FanRoot G x y).Adj v w),
        T.col.colour g ≠ T.gamma → T.col.colour g ≠ m → U.col.colour g = T.col.colour g) ∧
      (∀ {v : V} (g : (FanRoot G x y).Adj v t),
        U.col.colour g = Equiv.swap T.gamma m (T.col.colour g)) ∧
      U.col.Missing z0 T.gamma := by
  classical
  have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
  have hmf : m ≠ T.col.colour f0 := fun h => hmy f0 h.symm
  have h0m : ¬ T.col.Missing z0 m := fun h =>
    hmg (stem_missing_only R hG T hz0x hz0y f0 hf0 h)
  have hl := stem_link R hG T hz0x hz0y f0 hf0 h0 hmg hmf (.inr rfl) hmy
  have hsep : ¬ (T.col.twoColour T.gamma m).Reachable t y := by
    intro h
    exact T.col.three_kempe_ends_separate hz0y.symm hty.symm htz.symm
      (endpoint_of_present_missing T.col T.py hmy)
      (endpoint_of_missing_present T.col h0 h0m)
      (endpoint_of_present_missing T.col hgt hmt) hl.symm h.symm
  have hsep0 : ¬ (T.col.twoColour T.gamma m).Reachable t z0 :=
    fun h => hsep (h.trans hl)
  let ψ := T.col.kempeSwap T.gamma m t
  have hpx : ¬ ψ.Missing x T.gamma := by
    have hmx : ¬ T.col.Missing x m := fun h => hG ⟨T.col.restoreEdge m h hmy⟩
    by_cases h : (T.col.twoColour T.gamma m).Reachable t x
    · intro hm
      have hh := (T.col.missing_kempeSwap T.gamma m T.gamma t x h).1 hm
      rw [Equiv.swap_apply_left] at hh
      exact hmx hh
    · exact fun hm => T.px ((T.col.missing_kempeSwap_of_not_reachable T.gamma m T.gamma t x h).1 hm)
  let U : Table G x y := ⟨ψ,T.gamma,hpx,
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable T.gamma m T.gamma t y hsep).1 h)⟩
  refine ⟨U,rfl,(T.col.missing_kempeSwap T.gamma m T.gamma t t SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_left]; exact hmt),
    fun f => T.col.kempeSwap_colour_of_not_reachable _ _ f hsep,?_,?_,
    (T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ hsep0).2 h0⟩
  · intro v w g hg hm
    change ψ.colour g = T.col.colour g
    by_cases h : (T.col.twoColour T.gamma m).Reachable t v
    · rw [T.col.kempeSwap_colour_of_reachable _ _ g h,Equiv.swap_apply_of_ne_of_ne hg hm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ g h
  · intro v g
    exact (ψ.symmetric g).trans ((T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl).trans
      (congrArg (Equiv.swap T.gamma m) (T.col.symmetric g.symm)))

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.centre_vacancy_low
#print axioms Main7A2.AuditSpecial.NearSeven.common_swap_protected
