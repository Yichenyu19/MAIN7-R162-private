import Main7A2.R68CNearSevenCaseTwoOne
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Prepare the first pivot's leaf vacancy while protecting a
prescribed centre-missing arm colour globally. -/
theorem prepare_leaf_protected_colour (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {t0 : V} (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (ht0 : G.degree t0 ≤ 5)
    {a b : Fin 7} (ha : T.col.Missing x a) (hb : T.col.Missing y b)
    (hg : ¬ T.col.Missing t0 T.gamma) :
    ∃ U : Table G x y, Protected T U ∧ U.col.Missing t0 a ∧
      ∀ {v w : V} (g : (FanRoot G x y).Adj v w), T.col.colour g = b → U.col.colour g = b := by
  classical
  by_cases hat : T.col.Missing t0 a
  · exact ⟨T,protected_refl T,hat,fun _ h => h⟩
  have hcnt := T.col.degree_add_fanMissing R.edge t0
  simp only [ht0x,ht0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (T.col.retainedMissing univ t0).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hdb : d ≠ b := fun h => hdn (by simp [h])
  have hdg : d ≠ T.gamma := fun h => hg (h ▸ hdt)
  have hab : a ≠ b := fun h => hG ⟨T.col.restoreEdge a ha (h.symm ▸ hb)⟩
  have finish (S : Table G x y) (hS : Protected T S)
      (hfixed : ∀ {v w : V} (g : (FanRoot G x y).Adj v w), T.col.colour g = b → S.col.colour g = b)
      {m : Fin 7} (hmy : S.col.Missing y m) (hmt : S.col.Missing t0 m) (hmb : m ≠ b) :
      ∃ U : Table G x y, Protected T U ∧ U.col.Missing t0 a ∧
        ∀ {v w : V} (g : (FanRoot G x y).Adj v w), T.col.colour g = b → U.col.colour g = b := by
    obtain ⟨U,hU,hmiss,_,hfix⟩ :=
      cross_swap R hG S ht0x ht0y ((hS.2.1 a).2 ha) hmy (.inr hmt)
    refine ⟨U,protected_trans hS hU,(hmiss a).2 (by rw [Equiv.swap_apply_left]; exact hmt),?_⟩
    intro v w g h
    have hg := hfixed g h
    exact (hfix g (hg.trans_ne hab.symm) (hg.trans_ne hmb.symm)).trans hg
  rcases palette R hG T hdg with hdx | hdy
  · have hcy := T.col.degree_add_fanMissing R.edge y
    simp [R.dy] at hcy
    obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({b}:Finset (Fin 7)).card < (T.col.retainedMissing univ y).card by simp; omega)
    have hmy := (mem_filter.mp hm).2
    have hmb : m ≠ b := fun h => hmn (by simp [h])
    obtain ⟨S,hS,hmiss,_,hfix⟩ := cross_swap R hG T ht0x ht0y hdx hmy (.inl hdt)
    exact finish S hS (fun g h => (hfix g (h.trans_ne hdb.symm) (h.trans_ne hmb.symm)).trans h)
      ((hS.2.2.1 m).2 hmy) ((hmiss m).2 (by rw [Equiv.swap_apply_right]; exact hdt)) hmb
  · exact finish T (protected_refl T) (fun _ h => h) hdy hdt hdb

/-- Simultaneously prepare the noncommon bad stem for pivoting and
the common bad stem for the retained-palette contradiction. -/
theorem prepare_common_bad (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (ht0 : G.degree t0 ≤ 5) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) :
    ∃ (U : Table G x y) (m : Fin 7), Protected T U ∧
      U.col.Missing t0 (U.col.colour f0) ∧
      U.col.Missing y (U.col.colour g) ∧
      U.col.Missing t m ∧ (m = U.gamma ∨ U.col.Missing y m) := by
  classical
  obtain ⟨S,hS,hbS⟩ := centre_arm R hG T htx hty ht f g hf
  let a := S.col.colour f0
  let b := S.col.colour g
  have hf0S : S.col.colour f0 ≠ S.gamma := by rw [hS.2.2.2.1 f0,hS.1]; exact hf0
  have ha : S.col.Missing x a := (palette R hG S hf0S).resolve_right (fun h => h f0 rfl)
  have hg0 := strong_arm R hG S hz0x ht0x ht0y ht0 f0 g0 hf0S
  obtain ⟨W,hW,ha0,hbfix⟩ :=
    prepare_leaf_protected_colour R hG S ht0x ht0y ht0 ha hbS
      (fun h => h g0.symm ((S.col.symmetric g0.symm).trans hg0))
  have hWg : W.col.colour g = b := hbfix g rfl
  have hbW : W.col.Missing y b := (hW.2.2.1 b).2 hbS
  have hWf0 : W.col.colour f0 = a := hW.2.2.2.1 f0
  have hSW := protected_trans hS hW
  by_cases hg : W.col.Missing t W.gamma
  · exact ⟨W,W.gamma,hSW,hWf0.symm ▸ ha0,hWg.symm ▸ hbW,hg,.inl rfl⟩
  by_cases hex : ∃ m, W.col.Missing y m ∧ W.col.Missing t m
  · obtain ⟨m,hmy,hmt⟩ := hex
    exact ⟨W,m,hSW,hWf0.symm ▸ ha0,hWg.symm ▸ hbW,hmt,.inr hmy⟩
  have hcnt := W.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < (W.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hda : d ≠ a := fun h => hdn (by simp [h])
  have hdg : d ≠ W.gamma := fun h => hg (h ▸ hdt)
  have hdx := (palette R hG W hdg).resolve_right (fun h => hex ⟨d,h,hdt⟩)
  have hcy := W.col.degree_add_fanMissing R.edge y
  simp [R.dy] at hcy
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (W.col.retainedMissing univ y).card by simp; omega)
  have hmy := (mem_filter.mp hm).2
  have hmb : m ≠ b := fun h => hmn (by simp [h])
  have ham : a ≠ m := fun h =>
    hG ⟨W.col.restoreEdge a ((hW.2.1 a).2 ha) (h.symm ▸ hmy)⟩
  have hbd : b ≠ d := fun h => hG ⟨W.col.restoreEdge d hdx (h ▸ hbW)⟩
  obtain ⟨ψ,hx,hy,hstar,hkeep,hmiss,_,hmt⟩ :=
    r46c_generic_exterior_swap hG R.edge htx hty W.col hdx hmy (.inl hdt)
  have hmg : m ≠ W.gamma := fun h => W.py (h ▸ hmy)
  let U : Table G x y := ⟨ψ,W.gamma,fun h => W.px ((hx _).1 h),fun h => W.py ((hy _).1 h)⟩
  have hU : Protected W U := ⟨rfl,hx,hy,hstar,
    fun f hf => (hkeep f (hf.trans_ne hdg.symm) (hf.trans_ne hmg.symm)).trans hf,
    fun v h => hmiss hdg.symm hmg.symm h⟩
  have haU : U.col.Missing t0 a := hmiss hda.symm ham ha0
  have hbU : U.col.colour g = b :=
    (hkeep g (hWg.trans_ne hbd) (hWg.trans_ne hmb.symm)).trans hWg
  have haF : U.col.colour f0 = a := (hstar f0).trans hWf0
  exact ⟨U,m,protected_trans hSW hU,haF.symm ▸ haU,
    hbU.symm ▸ (hy b).2 hbW,hmt.2 hdt,.inr ((hy m).2 hmy)⟩

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.prepare_leaf_protected_colour
#print axioms Main7A2.AuditSpecial.NearSeven.prepare_common_bad
