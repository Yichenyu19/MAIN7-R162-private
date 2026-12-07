import Main7A2.R68CNearSevenTwoArmPreparation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

/-- Preservation of every old vacancy on the same root graph
implies equality of the missing palettes, by their fixed size. -/
theorem same_root_missing_eq {k : ℕ} (e : G.Adj x y)
    (φ ψ : ProperEdgeColouring (FanRoot G x y) k) (v : V)
    (hm : ∀ a, φ.Missing v a → ψ.Missing v a) :
    ∀ a, ψ.Missing v a ↔ φ.Missing v a := by
  classical
  have hs : φ.retainedMissing univ v ⊆ ψ.retainedMissing univ v := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _,hm a (mem_filter.mp ha).2⟩
  have h1 := φ.degree_add_fanMissing e v
  have h2 := ψ.degree_add_fanMissing e v
  have he : φ.retainedMissing univ v = ψ.retainedMissing univ v :=
    eq_of_subset_of_card_le hs (by omega)
  intro a
  have h : a ∈ ψ.retainedMissing univ v ↔ a ∈ φ.retainedMissing univ v := by rw [he]
  simpa [retainedMissing] using h

variable (R : Root G x y)
include R

/-- Case 2.1: two noncommon stems with full supports cannot both
have remote low arms. The pivot and its inverse act on real
root-deleted graphs. -/
theorem two_noncommon_bad_impossible (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (hz0 : G.degree z0 = 7) (hz : G.degree z = 7)
    (ht0 : G.degree t0 ≤ 5) (ht : G.degree t ≤ 5)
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
  have hCxm (p : Fin 7) (hp : U.col.Missing x p) : C.Missing x p := by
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
  have hCym (p : Fin 7) (hp : U.col.Missing y p) : C.Missing y p := by
    have h1 := hY p hp
    have h2 : S.Missing y p := (P.missing_kempeSwap_of_not_reachable _ _ p _ _ sepY).2 h1
    have h3 : W.Missing y p := (hWy p).2 h2
    have h4 : B.Missing y p := hBmiss (.inr ⟨f0.ne,ht0y.symm⟩) h3
    exact (hCY p).2 h4
  let D : Table G x y := ⟨C,δ,
    fun h => U.px ((same_root_missing_eq R.edge U.col C x hCxm δ).1 h),
    fun h => U.py ((same_root_missing_eq R.edge U.col C y hCym δ).1 h)⟩
  have hfD : D.col.colour f ≠ D.gamma := hCf.trans_ne hfU
  have hgD := strong_arm R hG D hzx htx hty ht f g hfD
  exact hmδ (hCg.symm.trans hgD)

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.same_root_missing_eq
#print axioms Main7A2.AuditSpecial.NearSeven.two_noncommon_bad_impossible
