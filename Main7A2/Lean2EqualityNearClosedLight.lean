import Main7A2.Lean2EqualityNearPivotLight

/-! Inherited R99 proof; light import and namespace only. -/

noncomputable section

-- Generalized from AuditR87NearSixCaseTwoPreparation (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Prepare the first pivot's leaf vacancy while protecting a
prescribed centre-missing arm colour globally. -/
theorem prepare_leaf_protected_colour (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {t0 : V} (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (ht0 : G.degree t0 ≤ 4)
    {a b : Fin 6} (ha : T.col.Missing x a) (hb : T.col.Missing y b)
    (hg : ¬ T.col.Missing t0 T.gamma) :
    ∃ U : Table G x y, Protected T U ∧ U.col.Missing t0 a ∧
      ∀ {v w : V} (g : (FanRoot G x y).Adj v w), T.col.colour g = b → U.col.colour g = b := by
  classical
  by_cases hat : T.col.Missing t0 a
  · exact ⟨T,protected_refl T,hat,fun _ h => h⟩
  have hcnt := T.col.degree_add_fanMissing R.edge t0
  simp only [ht0x,ht0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 6)).card < (T.col.retainedMissing univ t0).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hdb : d ≠ b := fun h => hdn (by simp [h])
  have hdg : d ≠ T.gamma := fun h => hg (h ▸ hdt)
  have hab : a ≠ b := fun h => hG ⟨T.col.restoreEdge a ha (h.symm ▸ hb)⟩
  have finish (S : Table G x y) (hS : Protected T S)
      (hfixed : ∀ {v w : V} (g : (FanRoot G x y).Adj v w), T.col.colour g = b → S.col.colour g = b)
      {m : Fin 6} (hmy : S.col.Missing y m) (hmt : S.col.Missing t0 m) (hmb : m ≠ b) :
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
    have hdy := R.dy
    simp at hcy
    obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({b}:Finset (Fin 6)).card < (T.col.retainedMissing univ y).card by simp; omega)
    have hmy := (mem_filter.mp hm).2
    have hmb : m ≠ b := fun h => hmn (by simp [h])
    obtain ⟨S,hS,hmiss,_,hfix⟩ := cross_swap R hG T ht0x ht0y hdx hmy (.inl hdt)
    exact finish S hS (fun g h => (hfix g (h.trans_ne hdb.symm) (h.trans_ne hmb.symm)).trans h)
      ((hS.2.2.1 m).2 hmy) ((hmiss m).2 (by rw [Equiv.swap_apply_right]; exact hdt)) hmb
  · exact finish T (protected_refl T) (fun _ h => h) hdy hdt hdb

/-- Simultaneously prepare the noncommon bad stem for pivoting and
the common bad stem for the retained-palette contradiction. -/
theorem prepare_common_bad (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (ht0 : G.degree t0 ≤ 4) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) :
    ∃ (U : Table G x y) (m : Fin 6), Protected T U ∧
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
    (show ({a}:Finset (Fin 6)).card < (W.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hda : d ≠ a := fun h => hdn (by simp [h])
  have hdg : d ≠ W.gamma := fun h => hg (h ▸ hdt)
  have hdx := (palette R hG W hdg).resolve_right (fun h => hex ⟨d,h,hdt⟩)
  have hcy := W.col.degree_add_fanMissing R.edge y
  have hdy := R.dy
  simp at hcy
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 6)).card < (W.col.retainedMissing univ y).card by simp; omega)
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

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.prepare_leaf_protected_colour
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.prepare_common_bad
end

-- Generalized from AuditR87NearSixCaseTwoTwo (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Case 2.2: the second bad stem is common-coloured. The actual
pivot and the general retained-palette lemma eliminate the pair. -/
theorem noncommon_common_bad_impossible (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (hz0 : G.degree z0 = 6) (hz : G.degree z = 6)
    (ht0 : G.degree t0 ≤ 4) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) : False := by
  classical
  obtain ⟨U,m,hU,ha0,hby,hmt,hm⟩ :=
    prepare_common_bad R hG T hz0x ht0x ht0y htx hty ht0 ht f0 g0 f g hf0 hf
  let a := U.col.colour f0
  let δ := U.gamma
  have haf : a ≠ δ := by dsimp [a,δ]; rw [hU.2.2.2.1 f0,hU.1]; exact hf0
  have hfU : U.col.colour f = δ := by dsimp [δ]; rw [hU.2.2.2.1 f,hU.1]; exact hf
  have haX : U.col.Missing x a := (palette R hG U haf).resolve_right (fun h => h f0 rfl)
  have hg0U : U.col.colour g0 = δ := strong_arm R hG U hz0x ht0x ht0y ht0 f0 g0 haf
  have hma : m ≠ a := by
    rcases hm with hm | hm
    · exact fun h => haf (h.symm.trans hm)
    · exact fun h => hm f0 h.symm
  have htz0 : t ≠ z0 := fun h => by rw [h] at ht; omega
  have hzt0 : z ≠ t0 := fun h => by rw [h] at hz; omega
  let e' : G.Adj z0 y := (fanRoot_adj_iff.mp f0).1.symm
  let f' : (FanRoot G z0 y).Adj y z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1.symm hzz0 f.ne.symm).symm
  let g' : (FanRoot G z0 y).Adj z t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1 hzz0 f.ne.symm
  obtain ⟨P,hkeep,hY,haway,hX,hfill,harm,hz0m,ht0m⟩ :=
    r46c_generic_arm_pivot U.col R.edge f0 g0 ht0x ht0y haX ha0
  have hPδ : P.Missing z0 δ := hg0U ▸ hz0m
  have hPt : P.Missing t m := haway hty htx hma hmt
  have hPf : P.colour f' = δ :=
    (hkeep f f' (quartic_pair_ne f0.ne ht0y.symm)).trans hfU
  have hPg : P.colour g' = U.col.colour g :=
    hkeep g g' (quartic_pair_ne hzz0 hzt0)
  have hfK : P.colour f' ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    exact (mem_filter.mp hh).2.1 (hPf.symm ▸ hPδ)
  have hgK : P.colour g' ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    exact (mem_filter.mp hh).2.2 (hPg.symm ▸ hY _ hby)
  have hmK : m ∉ AuditGeneralPalette.commonPresent P := by
    intro hh
    rcases hm with he | he
    · exact (mem_filter.mp hh).2.1 (he.symm ▸ hPδ)
    · exact (mem_filter.mp hh).2.2 (hY _ he)
  exact Main7A2.Lean2Equality.Physical.retained_arm_no_covered_vacancy hG e' (by omega) (by have h := R.dy; omega)
    hzz0 htz0 hty P f' g' hfK hgK hmK hPt

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.noncommon_common_bad_impossible
end

-- Generalized from AuditR87NearSixClosed (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- All four nonroot neighbours of the five-degree centre are
full. At most one need be discarded. -/
theorem all_full_good (hF : EdgeMinimalObstruction G 6)
    (hfull : ∀ z, G.Adj y z → z ≠ x → G.degree z = 6) :
    G.degree y - 2 ≤ (GoodSixSlots G y x).card := by
  classical
  obtain ⟨φ⟩ := hF.colour_delete_edge R.edge
  obtain ⟨γ,hγ⟩ := AuditGeneralPalette.near_common_unique hF.uncolourable R.edge
    (by exact R.sum) φ
  have hmem : γ ∈ AuditGeneralPalette.commonPresent φ := by rw [hγ]; simp
  let T : Table G x y := ⟨φ,γ,(mem_filter.mp hmem).2.1,(mem_filter.mp hmem).2.2⟩
  let A := (G.neighborFinset y).erase x
  have hAx : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 R.edge.symm
  have hcard : A.card = G.degree y - 1 := by
    dsimp [A]
    rw [card_erase_of_mem hAx,SimpleGraph.card_neighborFinset_eq_degree]
  have hnonroot {z : V} (f : (FanRoot G x y).Adj y z) : z ≠ x := by
    intro h
    subst z
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hA {z : V} (f : (FanRoot G x y).Adj y z) : z ∈ A :=
    mem_erase.mpr ⟨hnonroot f,(G.mem_neighborFinset y z).2 (fanRoot_adj_iff.mp f).1⟩
  by_cases hbad : ∃ (z0 : V) (f0 : (FanRoot G x y).Adj y z0),
      T.col.colour f0 ≠ T.gamma ∧ z0 ∉ GoodSixSlots G y x
  · obtain ⟨z0,f0,hf0,hbad0⟩ := hbad
    have hz0x := hnonroot f0
    have hz0 := hfull z0 (fanRoot_adj_iff.mp f0).1 hz0x
    obtain ⟨t0,ht0y,ht0x,et0,ht0⟩ :
        ∃ t0, t0 ≠ y ∧ t0 ≠ x ∧ G.Adj z0 t0 ∧ G.degree t0 ≤ 4 := by
      by_contra hn
      apply hbad0
      refine mem_filter.mpr ⟨(G.mem_neighborFinset y z0).2 (fanRoot_adj_iff.mp f0).1,hz0x,hz0,?_⟩
      intro t hty htx et
      by_contra h
      exact hn ⟨t,hty,htx,et,by omega⟩
    let g0 : (FanRoot G x y).Adj z0 t0 :=
      (fanRoot_adj_of_ne et0.symm ht0x ht0y).symm
    have hsub : A.erase z0 ⊆ GoodSixSlots G y x := by
      intro z hzmem
      obtain ⟨hzz0,hzA⟩ := mem_erase.mp hzmem
      obtain ⟨hzx,hzN⟩ := mem_erase.mp hzA
      have ez := (G.mem_neighborFinset y z).1 hzN
      have hz := hfull z ez hzx
      let f : (FanRoot G x y).Adj y z :=
        (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
      refine mem_filter.mpr ⟨hzN,hzx,hz,?_⟩
      intro t hty htx et
      by_contra h
      have ht : G.degree t ≤ 4 := by omega
      let g : (FanRoot G x y).Adj z t :=
        (fanRoot_adj_of_ne et.symm htx hty).symm
      by_cases hf : T.col.colour f = T.gamma
      · exact noncommon_common_bad_impossible R hF.uncolourable T hz0x hzx ht0x ht0y htx hty
          hzz0 hz0 hz ht0 ht f0 g0 f g hf0 hf
      · exact two_noncommon_bad_impossible R hF.uncolourable T hz0x hzx ht0x ht0y htx hty
          hzz0 hz0 hz ht0 ht f0 g0 f g hf0 hf
    have hc := card_le_card hsub
    rw [card_erase_of_mem (hA f0),hcard] at hc
    omega
  · obtain ⟨q,fq,hfq⟩ := T.col.exists_colour_of_not_missing T.py
    have hsub : A.erase q ⊆ GoodSixSlots G y x := by
      intro z hzmem
      obtain ⟨hzq,hzA⟩ := mem_erase.mp hzmem
      obtain ⟨hzx,hzN⟩ := mem_erase.mp hzA
      have ez := (G.mem_neighborFinset y z).1 hzN
      let f : (FanRoot G x y).Adj y z :=
        (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
      have hf : T.col.colour f ≠ T.gamma := fun h => T.col.proper f fq hzq (h.trans hfq.symm)
      by_contra hn
      exact hbad ⟨z,f,hf,hn⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (hA fq),hcard] at hc
    omega

end Main7A2.Lean2Equality.Physical.NearSixAny

#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.all_full_good
end

namespace Main7A2.Lean2Equality.Physical
open Main7 Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Both orientations of a six-colour near-tight root have all but
one of their nonroot neighbours good, in the actual obstruction. -/
theorem r99_nearGoodSix_any (F : SimpleGraph V) [DecidableRel F.Adj]
    (hF : EdgeMinimalObstruction F 6) (hcap : ∀ v, F.degree v ≤ 6)
    {x y : V} (e : F.Adj x y) (hx : F.degree x ≤ 5) (hy : F.degree y ≤ 5)
    (hsum : F.degree x + F.degree y = 9) :
    F.degree y - 2 ≤ (GoodSixSlots F y x).card := by
  classical
  let R : NearSixAny.Root F x y := ⟨e,hx,hy,hsum⟩
  by_cases h : ∃ z, F.Adj y z ∧ z ≠ x ∧ F.degree z < 6
  · obtain ⟨z,ez,hzx,hz⟩ := h
    exact NearSixAny.extra_nonfull_good R hF hcap ez hzx hz
  · exact NearSixAny.all_full_good R hF (fun z ez hzx => by
      have hu := hcap z
      by_contra hn
      exact h ⟨z,ez,hzx,by omega⟩)
end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.r99_nearGoodSix_any
