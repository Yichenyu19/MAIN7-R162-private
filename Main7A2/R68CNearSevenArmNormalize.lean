import Main7A2.R68CNearSevenNoncommonPair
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

/-- The retained noncommon stem ends at degree at least five. -/
theorem stem_degree (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma) :
    6 ≤ G.degree z := by
  classical
  have hc := T.col.degree_add_fanMissing R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hc
  have hsub : T.col.retainedMissing univ z ⊆ {T.gamma} := by
    intro a ha
    exact mem_singleton.mpr (stem_missing_only R hG T hzx hzy f hf (mem_filter.mp ha).2)
  have hcard := card_le_card hsub
  rw [card_singleton] at hcard
  omega

theorem cross_swap (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) {a m : Fin 7}
    (ha : T.col.Missing x a) (hm : T.col.Missing y m)
    (ht : T.col.Missing t a ∨ T.col.Missing t m) :
    ∃ U : Table G x y, Protected T U ∧
      (∀ c, U.col.Missing t c ↔ T.col.Missing t (Equiv.swap a m c)) ∧
      (∀ {v : V} (g : (FanRoot G x y).Adj v t),
        U.col.colour g = Equiv.swap a m (T.col.colour g)) ∧
      (∀ {v w : V} (g : (FanRoot G x y).Adj v w),
        T.col.colour g ≠ a → T.col.colour g ≠ m → U.col.colour g = T.col.colour g) := by
  classical
  obtain ⟨hx,hy⟩ := r46c_generic_exterior_separation hG R.edge T.col htx hty ha hm ht
  let ψ := T.col.kempeSwap a m t
  have hax : a ≠ T.gamma := fun h => T.px (h ▸ ha)
  have hmy : m ≠ T.gamma := fun h => T.py (h ▸ hm)
  let U : Table G x y := ⟨ψ,T.gamma,
    fun h => T.px ((T.col.missing_kempeSwap_of_not_reachable a m T.gamma t x hx).1 h),
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable a m T.gamma t y hy).1 h)⟩
  have hfix {v w : V} (g : (FanRoot G x y).Adj v w)
      (hga : T.col.colour g ≠ a) (hgm : T.col.colour g ≠ m) :
      U.col.colour g = T.col.colour g := by
    change ψ.colour g = T.col.colour g
    by_cases h : (T.col.twoColour a m).Reachable t v
    · rw [T.col.kempeSwap_colour_of_reachable _ _ g h,Equiv.swap_apply_of_ne_of_ne hga hgm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ g h
  refine ⟨U,⟨rfl,fun c => T.col.missing_kempeSwap_of_not_reachable _ _ c _ _ hx,
    fun c => T.col.missing_kempeSwap_of_not_reachable _ _ c _ _ hy,
    fun f => T.col.kempeSwap_colour_of_not_reachable _ _ f hy,?_,?_⟩,
    fun c => T.col.missing_kempeSwap _ _ c _ _ SimpleGraph.Reachable.rfl,?_,hfix⟩
  · intro v w f hf
    exact (hfix f (hf.trans_ne hax.symm) (hf.trans_ne hmy.symm)).trans hf
  · intro v hv
    by_cases h : (T.col.twoColour a m).Reachable t v
    · apply (T.col.missing_kempeSwap _ _ _ _ _ h).2
      rw [Equiv.swap_apply_of_ne_of_ne hax.symm hmy.symm]; exact hv
    · exact (T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ h).2 hv
  · intro v g
    exact (ψ.symmetric g).trans ((T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl).trans
      (congrArg (Equiv.swap a m) (T.col.symmetric g.symm)))

/-- A common stem with a strong arm can have its arm colour
moved into the centre's missing palette, preserving the common
colour and the centre star. -/
theorem centre_arm (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 5)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f = T.gamma) :
    ∃ U : Table G x y, Protected T U ∧ U.col.Missing y (U.col.colour g) := by
  classical
  obtain ⟨S,m,hS,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have hfS : S.col.colour f = S.gamma := (hS.2.2.2.1 f).trans (hf.trans hS.1.symm)
  have hgS : S.col.colour g ≠ S.gamma := fun h =>
    S.col.proper g f.symm hty (h.trans (hfS.symm.trans (S.col.symmetric f)))
  rcases palette R hG S hgS with hax | hay
  · obtain ⟨U,hU,_,harm,_⟩ := cross_swap R hG S htx hty hax hmy (.inr hmt)
    have he : U.col.colour g = m := by rw [harm g,Equiv.swap_apply_left]
    exact ⟨U,protected_trans hS hU,he.symm ▸ (hU.2.2.1 _).2 hmy⟩
  · exact ⟨S,hS,hay⟩

/-- With a protected arm colour missing at the centre, obtain
a second centre vacancy at the remote low end without changing
that arm. -/
theorem other_centre_vacancy (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 5)
    (g : (FanRoot G x y).Adj z t)
    (hb : T.col.Missing y (T.col.colour g)) :
    ∃ (U : Table G x y) (m : Fin 7), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m ∧ U.col.colour g = T.col.colour g := by
  classical
  have hc := T.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hc
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.gamma}:Finset (Fin 7)).card < (T.col.retainedMissing univ t).card by simp; omega)
  have hat := (mem_filter.mp ha).2
  have hag : a ≠ T.gamma := fun h => han (by simp [h])
  have hab : T.col.colour g ≠ a := fun h =>
    hat g.symm ((T.col.symmetric g.symm).trans h)
  rcases palette R hG T hag with hax | hay
  · have hcy := T.col.degree_add_fanMissing R.edge y
    simp [R.dy] at hcy
    obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({T.col.colour g}:Finset (Fin 7)).card < (T.col.retainedMissing univ y).card by simp; omega)
    have hmy := (mem_filter.mp hm).2
    have hbm : T.col.colour g ≠ m := fun h => hmn (by simp [h])
    obtain ⟨U,hU,hmiss,_,hfix⟩ := cross_swap R hG T htx hty hax hmy (.inl hat)
    exact ⟨U,m,hU,(hU.2.2.1 _).2 hmy,
      (hmiss m).2 (by rw [Equiv.swap_apply_right]; exact hat),hfix g hab hbm⟩
  · exact ⟨T,a,protected_refl T,hay,hat,rfl⟩

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.stem_degree
#print axioms Main7A2.AuditSpecial.NearSeven.cross_swap
#print axioms Main7A2.AuditSpecial.NearSeven.centre_arm
#print axioms Main7A2.AuditSpecial.NearSeven.other_centre_vacancy
