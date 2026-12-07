import Main7A2.Lean2EqualityNearCoreLight

/-! Inherited R99 proof; light import and namespace only. -/

noncomputable section

-- Generalized from AuditR87NearSixPivotPreparation (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- At a low endpoint presenting the common colour, reserve one
centre vacancy and a prescribed leaf vacancy simultaneously. -/
theorem prepare_pivot (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 4)
    {a : Fin 6} (ha : T.col.Missing x a)
    (hg : ¬ T.col.Missing t T.gamma) :
    ∃ (U : Table G x y) (m : Fin 6), Protected T U ∧
      U.col.Missing t a ∧ U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  obtain ⟨S,m,hS,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have haS := (hS.2.1 a).2 ha
  have hgS : ¬ S.col.Missing t S.gamma := by
    intro hm
    obtain ⟨v,e,he⟩ := T.col.exists_colour_of_not_missing hg
    exact hm e ((hS.2.2.2.2.1 e he).trans hS.1.symm)
  have ham : a ≠ m := fun h => hG ⟨S.col.restoreEdge a haS (h.symm ▸ hmy)⟩
  by_cases hat : S.col.Missing t a
  · exact ⟨S,m,hS,hat,hmy,hmt⟩
  have hcnt := S.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m}:Finset (Fin 6)).card < (S.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hdm : d ≠ m := fun h => hdn (by simp [h])
  have hdg : d ≠ S.gamma := fun h => hgS (h ▸ hdt)
  have hda : d ≠ a := fun h => hat (h ▸ hdt)
  have finish (W : Table G x y) (hW : Protected S W)
      {b : Fin 6} (hby : W.col.Missing y b) (hbt : W.col.Missing t b)
      (hbm : b ≠ m) (hmW : W.col.Missing t m) :
      ∃ (U : Table G x y) (m' : Fin 6), Protected T U ∧
        U.col.Missing t a ∧ U.col.Missing y m' ∧ U.col.Missing t m' := by
    obtain ⟨U,hU,hmiss,_,_⟩ :=
      cross_swap R hG W htx hty ((hW.2.1 a).2 haS) hby (.inr hbt)
    refine ⟨U,m,protected_trans hS (protected_trans hW hU),
      (hmiss a).2 (by rw [Equiv.swap_apply_left]; exact hbt),
      (hU.2.2.1 m).2 ((hW.2.2.1 m).2 hmy),?_⟩
    exact (hmiss m).2 (by rw [Equiv.swap_apply_of_ne_of_ne ham.symm hbm.symm]; exact hmW)
  rcases palette R hG S hdg with hdx | hdy
  · have hcy := S.col.degree_add_fanMissing R.edge y
    have hdy := R.dy
    simp at hcy
    obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({m}:Finset (Fin 6)).card < (S.col.retainedMissing univ y).card by simp; omega)
    have hby := (mem_filter.mp hb).2
    have hbm : b ≠ m := fun h => hbn (by simp [h])
    obtain ⟨W,hW,hmiss,_,_⟩ := cross_swap R hG S htx hty hdx hby (.inl hdt)
    exact finish W hW ((hW.2.2.1 b).2 hby)
      ((hmiss b).2 (by rw [Equiv.swap_apply_right]; exact hdt)) hbm
      ((hmiss m).2 (by rw [Equiv.swap_apply_of_ne_of_ne hdm.symm hbm.symm]; exact hmt))
  · exact finish S (protected_refl S) hdy hdt hdm hmt

/-- Every centre-missing colour at a strong-arm endpoint on
a noncommon stem is linked to the centre by the common colour. -/
theorem strong_arm_centre_link (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z t : V} (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (ht : G.degree t ≤ 4)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f ≠ T.gamma) {m : Fin 6}
    (hmy : T.col.Missing y m) (hmt : T.col.Missing t m) :
    (T.col.twoColour T.gamma m).Reachable t y := by
  classical
  by_contra hn
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hmx : ¬ T.col.Missing x m := fun h => hG ⟨T.col.restoreEdge m h hmy⟩
  let ψ := T.col.kempeSwap T.gamma m t
  have hpx : ¬ ψ.Missing x T.gamma := by
    by_cases h : (T.col.twoColour T.gamma m).Reachable t x
    · intro hm
      have hh := (T.col.missing_kempeSwap T.gamma m T.gamma t x h).1 hm
      rw [Equiv.swap_apply_left] at hh
      exact hmx hh
    · exact fun hm => T.px ((T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ h).1 hm)
  let U : Table G x y := ⟨ψ,T.gamma,hpx,
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ hn).1 h)⟩
  have hfU : U.col.colour f ≠ U.gamma := by
    change ψ.colour f ≠ T.gamma
    rw [T.col.kempeSwap_colour_of_not_reachable _ _ f hn]
    exact hf
  have hgU := strong_arm R hG U hzx htx hty ht f g hfU
  have he : ψ.colour g = m := by
    rw [ψ.symmetric g,T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl,
      T.col.symmetric g.symm,hg,Equiv.swap_apply_left]
  exact T.py (he.symm.trans hgU ▸ hmy)

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.prepare_pivot
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.strong_arm_centre_link
end

-- Generalized from AuditR87NearSixTwoArmPreparation (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Two distinct strong-arm endpoints cannot share a centre vacancy
when their stems are noncommon. -/
theorem two_arm_no_shared_centre (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (htt0 : t ≠ t0) (ht0 : G.degree t0 ≤ 4) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma)
    {m : Fin 6} (hmy : T.col.Missing y m) (hm0 : T.col.Missing t0 m)
    (hmt : T.col.Missing t m) : False := by
  have hg0 := strong_arm R hG T hz0x ht0x ht0y ht0 f0 g0 hf0
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hp0 : ¬ T.col.Missing t0 T.gamma := fun h => h g0.symm ((T.col.symmetric g0.symm).trans hg0)
  have hp : ¬ T.col.Missing t T.gamma := fun h => h g.symm ((T.col.symmetric g.symm).trans hg)
  have hl0 := strong_arm_centre_link R hG T hz0x ht0x ht0y ht0 f0 g0 hf0 hmy hm0
  have hl := strong_arm_centre_link R hG T hzx htx hty ht f g hf hmy hmt
  exact T.col.three_kempe_ends_separate ht0y.symm hty.symm htt0.symm
    (endpoint_of_present_missing T.col T.py hmy)
    (endpoint_of_present_missing T.col hp0 hm0)
    (endpoint_of_present_missing T.col hp hmt) hl0.symm hl.symm

/-- Prepare the pivot endpoint with its stem vacancy and prepare
the other endpoint with a different centre vacancy, simultaneously. -/
theorem prepare_two_arms (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (htt0 : t ≠ t0) (ht0 : G.degree t0 ≤ 4) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma) :
    ∃ (U : Table G x y) (m0 m : Fin 6), Protected T U ∧
      U.col.Missing t0 (U.col.colour f0) ∧ U.col.Missing y m0 ∧
      U.col.Missing t0 m0 ∧ U.col.Missing y m ∧ U.col.Missing t m ∧ m ≠ m0 := by
  classical
  let a := T.col.colour f0
  have ha : T.col.Missing x a := (palette R hG T hf0).resolve_right (fun h => h f0 rfl)
  have hg0 := strong_arm R hG T hz0x ht0x ht0y ht0 f0 g0 hf0
  obtain ⟨S,m0,hS,ha0,hm0y,hm00⟩ :=
    prepare_pivot R hG T ht0x ht0y ht0 ha (fun h => h g0.symm ((T.col.symmetric g0.symm).trans hg0))
  have hf0S : S.col.colour f0 ≠ S.gamma := by rw [hS.2.2.2.1 f0,hS.1]; exact hf0
  have hfS : S.col.colour f ≠ S.gamma := by rw [hS.2.2.2.1 f,hS.1]; exact hf
  have hgS := strong_arm R hG S hzx htx hty ht f g hfS
  by_cases hex : ∃ m, S.col.Missing y m ∧ S.col.Missing t m
  · obtain ⟨m,hmy,hmt⟩ := hex
    have hne : m ≠ m0 := by
      intro he
      subst m
      exact two_arm_no_shared_centre R hG S hz0x hzx ht0x ht0y htx hty
        htt0 ht0 ht f0 g0 f g hf0S hfS hm0y hm00 hmt
    exact ⟨S,m0,m,hS,(hS.2.2.2.1 f0).symm ▸ ha0,hm0y,hm00,hmy,hmt,hne⟩
  have hcnt := S.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 6)).card < (S.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hda : d ≠ a := fun h => hdn (by simp [h])
  have hdg : d ≠ S.gamma := fun h =>
    hdt g.symm ((S.col.symmetric g.symm).trans (hgS.trans h.symm))
  have hdx : S.col.Missing x d :=
    (palette R hG S hdg).resolve_right (fun h => hex ⟨d,h,hdt⟩)
  have hcy := S.col.degree_add_fanMissing R.edge y
  have hdy := R.dy
  simp at hcy
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m0}:Finset (Fin 6)).card < (S.col.retainedMissing univ y).card by simp; omega)
  have hmy := (mem_filter.mp hm).2
  have hmm0 : m ≠ m0 := fun h => hmn (by simp [h])
  have hax := (hS.2.1 a).2 ha
  have ham : a ≠ m := fun h => hG ⟨S.col.restoreEdge a hax (h.symm ▸ hmy)⟩
  have hm0d : m0 ≠ d := fun h => hG ⟨S.col.restoreEdge d hdx (h ▸ hm0y)⟩
  obtain ⟨ψ,hx,hy,hstar,hkeep,hmiss,_,hmt⟩ :=
    r46c_generic_exterior_swap hG R.edge htx hty S.col hdx hmy (.inl hdt)
  have hmg : m ≠ S.gamma := fun h => S.py (h ▸ hmy)
  let U : Table G x y := ⟨ψ,S.gamma,fun h => S.px ((hx _).1 h),fun h => S.py ((hy _).1 h)⟩
  have hU : Protected S U := ⟨rfl,hx,hy,hstar,
    fun f hf => (hkeep f (hf.trans_ne hdg.symm) (hf.trans_ne hmg.symm)).trans hf,
    fun v h => hmiss hdg.symm hmg.symm h⟩
  have haU : U.col.Missing t0 a := hmiss hda.symm ham ha0
  have h0U : U.col.Missing t0 m0 := hmiss hm0d hmm0.symm hm00
  have hfa : U.col.colour f0 = a := (hstar f0).trans (hS.2.2.2.1 f0)
  exact ⟨U,m0,m,protected_trans hS hU,hfa.symm ▸ haU,
    (hy _).2 hm0y,h0U,(hy _).2 hmy,hmt.2 hdt,hmm0⟩

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.two_arm_no_shared_centre
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.prepare_two_arms
end

-- Generalized from AuditR87NearSixCaseTwoOne (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

variable (R : Root G x y)
include R

/-- Case 2.1: two noncommon stems with full supports cannot both
have remote low arms. The pivot and its inverse act on real
root-deleted graphs. -/
theorem two_noncommon_bad_impossible (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (hz0 : G.degree z0 = 6) (hz : G.degree z = 6)
    (ht0 : G.degree t0 ≤ 4) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma) : False := by
  classical
  have hg0 := strong_arm R hG T hz0x ht0x ht0y ht0 f0 g0 hf0
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have htt0 : t ≠ t0 := by
    intro h
    subst t
    exact T.col.proper g.symm g0.symm hzz0
      ((T.col.symmetric g.symm).trans (hg.trans (hg0.symm.trans (T.col.symmetric g0))))
  obtain ⟨U,m0,m,hU,ha0,hm0y,hm00,hmy,hmt,hmm0⟩ :=
    prepare_two_arms R hG T hz0x hzx ht0x ht0y htx hty htt0 ht0 ht f0 g0 f g hf0 hf
  let a := U.col.colour f0
  let δ := U.gamma
  have haf : a ≠ δ := by dsimp [a,δ]; rw [hU.2.2.2.1 f0,hU.1]; exact hf0
  have hfU : U.col.colour f ≠ δ := by dsimp [δ]; rw [hU.2.2.2.1 f,hU.1]; exact hf
  have haX : U.col.Missing x a := (palette R hG U haf).resolve_right (fun h => h f0 rfl)
  have hg0U : U.col.colour g0 = δ := strong_arm R hG U hz0x ht0x ht0y ht0 f0 g0 haf
  have hgU : U.col.colour g = δ := strong_arm R hG U hzx htx hty ht f g hfU
  have hmδ : m ≠ δ := fun h => U.py (show U.col.Missing y δ from h ▸ hmy)
  have hm0δ : m0 ≠ δ := fun h => U.py (show U.col.Missing y δ from h ▸ hm0y)
  have ham : a ≠ m := fun h => hmy f0 h
  have ham0 : a ≠ m0 := fun h => hm0y f0 h
  have htz0 : t ≠ z0 := fun h => by rw [h] at ht; omega
  have hzt0 : z ≠ t0 := fun h => by rw [h] at hz; omega
  let e' : G.Adj z0 y := (fanRoot_adj_iff.mp f0).1.symm
  let l : (FanRoot G z0 y).Adj y x :=
    (fanRoot_adj_of_ne R.edge hz0x.symm R.edge.ne).symm
  let f' : (FanRoot G z0 y).Adj y z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp f).1.symm hzz0 f.ne.symm).symm
  let g' : (FanRoot G z0 y).Adj z t :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1 hzz0 f.ne.symm
  let g0' : (FanRoot G z0 y).Adj z0 t0 :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp g0).1.symm g0.ne.symm ht0y).symm
  obtain ⟨P,hkeep,hY,haway,hX,hfill,harm,hz0m,ht0m⟩ :=
    r46c_generic_arm_pivot U.col R.edge f0 g0 ht0x ht0y haX ha0
  have hPδ : P.Missing z0 δ := hg0U ▸ hz0m
  have hPm : P.Missing y m := hY m hmy
  have hPm0 : P.Missing y m0 := hY m0 hm0y
  have hPt : P.Missing t m := haway hty htx ham.symm hmt
  have hPt0 : P.Missing t0 m0 := haway ht0y ht0x ham0.symm hm00
  have hPl : P.colour l = a := hfill l
  have hPf : P.colour f' = U.col.colour f := hkeep f f' (quartic_pair_ne f0.ne ht0y.symm)
  have hPg : P.colour g' = δ := (hkeep g g' (quartic_pair_ne hzz0 hzt0)).trans hgU
  have hPg0 : P.colour g0' = a := harm g0'
  -- The generic exterior exchange is at the remote endpoint.
  -- Its arm has the newly missing centre colour; the exact
  -- colour change is forced by the loss of that old vacancy.
  -- We use the explicit swap rather than an existential witness
  -- for this edge-colour assertion.
  obtain ⟨sepZ,sepY⟩ := r46c_generic_exterior_separation hG e' P htz0 hty hPδ hPm (.inr hPt)
  let S := P.kempeSwap δ m t
  have hSz : S.Missing z0 δ :=
    (P.missing_kempeSwap_of_not_reachable δ m δ t z0 sepZ).2 hPδ
  have hSy : S.Missing y m0 :=
    (P.missing_kempeSwap_of_not_reachable δ m m0 t y sepY).2 hPm0
  have hSm0 : S.Missing t0 m0 := missing_swap_fixed_colour P δ m m0 t t0 hm0δ hmm0.symm hPt0
  have hSg : S.colour g' = m := by
    rw [S.symmetric g',P.kempeSwap_colour_of_reachable _ _ g'.symm SimpleGraph.Reachable.rfl,
      P.symmetric g'.symm,hPg,Equiv.swap_apply_left]
  have hSl : S.colour l = a :=
    (P.kempeSwap_colour_of_not_reachable _ _ l sepY).trans hPl
  have hSf : S.colour f' = U.col.colour f :=
    (P.kempeSwap_colour_of_not_reachable _ _ f' sepY).trans hPf
  have hSg0 : S.colour g0' = a :=
    (P.kempeSwap_colour_of_not_reachable _ _ g0' sepZ).trans hPg0
  obtain ⟨W,hWz,hWy,hWstar,hWkeep,hWmiss,hWt0,_⟩ :=
    r46c_generic_exterior_swap hG e' g0.ne.symm ht0y S hSz hSy (.inr hSm0)
  have hWl : W.colour l = a := (hWstar l).trans hSl
  have hWf : W.colour f' = U.col.colour f := (hWstar f').trans hSf
  have hWg0 : W.colour g0' = a :=
    (hWkeep g0' (hSg0.trans_ne haf) (hSg0.trans_ne ham0)).trans hSg0
  have hWg : W.colour g' = m :=
    (hWkeep g' (hSg.trans_ne hmδ) (hSg.trans_ne hmm0)).trans hSg
  obtain ⟨B,hBg0,hBkeep,hBmiss,hBa,_⟩ :=
    r46c_generic_recolour W g0' ((hWz δ).2 hSz) (hWt0.2 hSm0)
  have hBl : B.colour l = a :=
    (hBkeep l (quartic_pair_ne f0.ne ht0y.symm)).trans hWl
  have hBf : B.colour f' = U.col.colour f :=
    (hBkeep f' (quartic_pair_ne f0.ne ht0y.symm)).trans hWf
  have hBg : B.colour g' = m :=
    (hBkeep g' (quartic_pair_ne hzz0 hzt0)).trans hWg
  obtain ⟨C,hCkeep,hCY,hCaway,hCX,hCfill,hCa⟩ :=
    r46c_generic_move_root B e' l (hBl.symm ▸ (hWg0 ▸ hBa))
  have hCf : C.colour f = U.col.colour f := (hCkeep f' f).trans hBf
  have hCg : C.colour g = m := (hCkeep g' g).trans hBg
  have hCxm (p : Fin 6) (hp : U.col.Missing x p) : C.Missing x p := by
    by_cases hpa : p = a
    · exact hpa.symm ▸ (hBl ▸ hCa)
    have hpδ : p ≠ δ := fun h => U.px (show U.col.Missing x δ from h ▸ hp)
    have hpm : p ≠ m := fun h => hG ⟨U.col.restoreEdge p hp (h.symm ▸ hmy)⟩
    have hpm0 : p ≠ m0 := fun h => hG ⟨U.col.restoreEdge p hp (h.symm ▸ hm0y)⟩
    have h1 : P.Missing x p := hX hpa hp
    have h2 : S.Missing x p := missing_swap_fixed_colour P δ m p t x hpδ hpm h1
    have h3 : W.Missing x p := hWmiss hpδ hpm0 h2
    have h4 : B.Missing x p := hBmiss (.inl hpδ) h3
    exact hCaway R.edge.ne hz0x.symm h4
  have hCym (p : Fin 6) (hp : U.col.Missing y p) : C.Missing y p := by
    have h1 := hY p hp
    have h2 : S.Missing y p := (P.missing_kempeSwap_of_not_reachable _ _ p _ _ sepY).2 h1
    have h3 : W.Missing y p := (hWy p).2 h2
    have h4 : B.Missing y p := hBmiss (.inr ⟨f0.ne,ht0y.symm⟩) h3
    exact (hCY p).2 h4
  let D : Table G x y := ⟨C,δ,
    fun h => U.px ((Main7A2.Lean2Equality.Physical.same_root_missing_eq R.edge U.col C x hCxm δ).1 h),
    fun h => U.py ((Main7A2.Lean2Equality.Physical.same_root_missing_eq R.edge U.col C y hCym δ).1 h)⟩
  have hfD : D.col.colour f ≠ D.gamma := hCf.trans_ne hfU
  have hgD := strong_arm R hG D hzx htx hty ht f g hfD
  exact hmδ (hCg.symm.trans hgD)

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.two_noncommon_bad_impossible
end
