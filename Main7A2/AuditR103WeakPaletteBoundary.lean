import Main7A2.AuditR84R66SharedSixGeometry
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.LockedBoundary
open PaletteBoundary NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

/-- Only cross-palette endpoint separation at the specified root is
needed. An elementary cover is sufficient, but is not necessary. -/
def RootSeparation (H : SimpleGraph V) (D : Finset V) (u : V) : Prop :=
  ∀ (φ : ProperEdgeColouring H 7) {z : V}, z ∉ D →
    ∀ {a b : Fin 7}, ¬ φ.Missing u a → φ.Missing u b →
      ((φ.Missing z a ∧ ¬ φ.Missing z b) ∨
        (¬ φ.Missing z a ∧ φ.Missing z b)) →
      ¬ (φ.twoColour a b).Reachable z u

theorem locked_endpoint_away (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (_hu : u ∈ D) {z : V} (hz : z ∉ D)
    {a b : Fin 7} (ha : a ∈ A) (hb : b ∉ A)
    (hZ : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z b)) :
    ¬ (T.col.twoColour a b).Reachable z u :=
  hcover T.col hz (fun h => (T.miss a).1 h ha) ((T.miss b).2 hb) hZ

theorem locked_swap_away (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (hu : u ∈ D) {z : V} (hz : z ∉ D)
    {a b : Fin 7} (ha : a ∈ A) (hb : b ∉ A)
    (hZ : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z b)) :
    ∃ U : BoundaryTable H D u A,
      (∀ v (e : H.Adj u v), U.col.colour e = T.col.colour e) ∧
      (∀ c, U.col.Missing z c ↔ T.col.Missing z (Equiv.swap a b c)) ∧
      (∀ v (e : H.Adj z v), U.col.colour e = Equiv.swap a b (T.col.colour e)) := by
  have hsep := locked_endpoint_away T hcover hu hz ha hb hZ
  let U : BoundaryTable H D u A :=
    ⟨T.col.kempeSwap a b z,
      fun c => (T.col.missing_kempeSwap_of_not_reachable a b c z u hsep).trans (T.miss c)⟩
  exact ⟨U,fun _ e => T.col.kempeSwap_colour_of_not_reachable a b e hsep,
    fun c => T.col.missing_kempeSwap a b c z z SimpleGraph.Reachable.rfl,
    fun _ e => T.col.kempeSwap_colour_of_reachable a b e SimpleGraph.Reachable.rfl⟩

theorem locked_two_edge_obstruction (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {a b : Fin 7} (he : T.col.colour e = a) (hf : T.col.colour f = b)
    (ha : a ∈ A) (hb : b ∉ A) (hm : T.col.Missing z a) : False := by
  have hsep := locked_endpoint_away T hcover hu hz ha hb (.inl ⟨hm,fun h => h f hf⟩)
  have h1 : (T.col.twoColour a b).Adj u w := ⟨e,.inl he⟩
  have h2 : (T.col.twoColour a b).Adj z w := ⟨f,.inr hf⟩
  exact hsep (h2.reachable.trans h1.reachable.symm)

/-- If the root's second missing palette has two distinct colours,
the stem colour cannot be missing at a remote endpoint. Four complete
cross exchanges suffice; all keep the same actual root table palettes. -/
theorem locked_stem_not_missing (T : BoundaryTable H D u A) (hcover : RootSeparation H D u) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {b₁ b₂ : Fin 7} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ¬ T.col.Missing z (T.col.colour e) := by
  classical
  intro hm
  let c := T.col.colour e
  let g := T.col.colour f
  have hc : c ∈ A := stem_mem T e
  have hgc : g ≠ c := hm f
  have hg : g ∈ A := by
    by_contra hn
    exact locked_two_edge_obstruction T hcover hu hz e f rfl rfl hc hn hm
  have hcb₁ : c ≠ b₁ := fun h => hb₁ (h ▸ hc)
  have hcb₂ : c ≠ b₂ := fun h => hb₂ (h ▸ hc)
  have hgb₁ : g ≠ b₁ := fun h => hb₁ (h ▸ hg)
  have hgb₂ : g ≠ b₂ := fun h => hb₂ (h ▸ hg)
  have allB (b : Fin 7) (hb : b ∉ A) : ¬ T.col.Missing z b := by
    intro h
    obtain ⟨U,hy,hmU,hzU⟩ := locked_swap_away T hcover hu hz hg hb
      (.inr ⟨fun h => h f rfl,h⟩)
    have hfU : U.col.colour f = b := by rw [hzU w f]; exact Equiv.swap_apply_left g b
    have hmc : U.col.Missing z c := (hmU c).2 (by
      rw [Equiv.swap_apply_of_ne_of_ne hgc.symm (show c ≠ b from fun e => hb (e ▸ hc))]
      exact hm)
    exact locked_two_edge_obstruction U hcover hu hz e f (hy w e) hfU hc hb hmc
  have hp₁ := allB b₁ hb₁
  have hp₂ := allB b₂ hb₂
  obtain ⟨U1,hy1,hm1,hz1⟩ := locked_swap_away T hcover hu hz hc hb₁
    (.inl ⟨hm,hp₁⟩)
  have hf1 : U1.col.colour f = g := by
    rw [hz1 w f]
    exact Equiv.swap_apply_of_ne_of_ne hgc hgb₁
  have hmB1 : U1.col.Missing z b₁ := (hm1 b₁).2 (by rw [Equiv.swap_apply_right]; exact hm)
  have hc1 : ¬ U1.col.Missing z c := by
    intro h
    have hh := (hm1 c).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hp₁ hh
  have hp21 : ¬ U1.col.Missing z b₂ := by
    intro h
    have hh := (hm1 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hcb₂.symm hbne.symm] at hh
    exact hp₂ hh
  obtain ⟨U2,hy2,hm2,hz2⟩ := locked_swap_away U1 hcover hu hz hg hb₁
    (.inr ⟨fun h => h f hf1,hmB1⟩)
  have hf2 : U2.col.colour f = b₁ := by rw [hz2 w f,hf1,Equiv.swap_apply_left]
  have hmg2 : U2.col.Missing z g := (hm2 g).2 (by rw [Equiv.swap_apply_left]; exact hmB1)
  have hc2 : ¬ U2.col.Missing z c := by
    intro h
    have hh := (hm2 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₁] at hh
    exact hc1 hh
  have hp22 : ¬ U2.col.Missing z b₂ := by
    intro h
    have hh := (hm2 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgb₂.symm hbne.symm] at hh
    exact hp21 hh
  obtain ⟨U3,hy3,hm3,hz3⟩ := locked_swap_away U2 hcover hu hz hg hb₂
    (.inl ⟨hmg2,hp22⟩)
  have hf3 : U3.col.colour f = b₁ := by
    rw [hz3 w f,hf2,Equiv.swap_apply_of_ne_of_ne hgb₁.symm hbne]
  have hmB2 : U3.col.Missing z b₂ := (hm3 b₂).2 (by rw [Equiv.swap_apply_right]; exact hmg2)
  have hc3 : ¬ U3.col.Missing z c := by
    intro h
    have hh := (hm3 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₂] at hh
    exact hc2 hh
  obtain ⟨U4,hy4,hm4,hz4⟩ := locked_swap_away U3 hcover hu hz hc hb₂
    (.inr ⟨hc3,hmB2⟩)
  have hf4 : U4.col.colour f = b₁ := by
    rw [hz4 w f,hf3,Equiv.swap_apply_of_ne_of_ne hcb₁.symm hbne]
  have hmc4 : U4.col.Missing z c := (hm4 c).2 (by rw [Equiv.swap_apply_left]; exact hmB2)
  exact locked_two_edge_obstruction U4 hcover hu hz e f
    ((hy4 w e).trans ((hy3 w e).trans ((hy2 w e).trans (hy1 w e)))) hf4 hc hb₁ hmc4

/-- With two complementary missing colours at y, every colour is
present at z on the actual path x-y-w-z. -/
theorem locked_tight_path_no_missing (T : BoundaryTable H D u A) (hcover : RootSeparation H D u) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {b₁ b₂ : Fin 7} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ∀ p, ¬ T.col.Missing z p := by
  classical
  intro p hp
  let c := T.col.colour e
  have hc := stem_mem T e
  have force {U : BoundaryTable H D u A} (he : U.col.colour e = c)
      {b : Fin 7} (hb : b ∉ A) (hm : U.col.Missing z b) : False := by
    have hn : ¬ U.col.Missing z c := by
      intro h
      exact locked_stem_not_missing U hcover hu hz e f hb₁ hb₂ hbne (he.symm ▸ h)
    obtain ⟨W,hy,hmW,_⟩ := locked_swap_away U hcover hu hz hc hb
      (.inr ⟨hn,hm⟩)
    have hm' : W.col.Missing z c := (hmW c).2 (by rw [Equiv.swap_apply_left]; exact hm)
    exact locked_stem_not_missing W hcover hu hz e f hb₁ hb₂ hbne
      (((hy w e).trans he).symm ▸ hm')
  by_cases hA : p ∈ A
  · by_cases hm : T.col.Missing z b₁
    · exact force rfl hb₁ hm
    · obtain ⟨U,hy,hmU,_⟩ := locked_swap_away T hcover hu hz hA hb₁
        (.inl ⟨hp,hm⟩)
      have hm' : U.col.Missing z b₁ := (hmU b₁).2 (by rw [Equiv.swap_apply_right]; exact hp)
      exact force (hy w e) hb₁ hm'
  · exact force rfl hA hp


theorem locked_adjacent_no_missing (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (hu : u ∈ D) (hz : z ∉ D)
    (e : H.Adj u z) (b : Fin 7) (hb : b ∉ A) :
    ∀ m, ¬ T.col.Missing z m := by
  classical
  intro m hm
  let a := T.col.colour e
  have ha : a ∈ A := stem_mem T e
  have force (U : BoundaryTable H D u A) (he : U.col.colour e = a)
      (q : Fin 7) (hq : q ∉ A) (hqm : U.col.Missing z q) : False := by
    have hap : ¬ U.col.Missing z a := fun h =>
      h e.symm ((U.col.symmetric e.symm).trans he)
    have hsep := locked_endpoint_away U hcover hu hz ha hq (.inr ⟨hap,hqm⟩)
    exact hsep (show (U.col.twoColour a q).Adj z u from
      ⟨e.symm,.inl ((U.col.symmetric e.symm).trans he)⟩).reachable
  by_cases h : m ∉ A
  · exact force T rfl m h hm
  · have hma : m ∈ A := by simpa using h
    by_cases hzb : T.col.Missing z b
    · exact force T rfl b hb hzb
    · obtain ⟨U,he,hM,_⟩ := locked_swap_away T hcover hu hz hma hb (.inl ⟨hm,hzb⟩)
      exact force U (he z e) b hb
        ((hM b).2 (by rw [Equiv.swap_apply_right]; exact hm))


theorem locked_slide_cross (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) {c d : Fin 7}
    (hc : ¬ T.col.Missing z c) (hd : T.col.Missing z d)
    (hcross : ¬ SameSide A c d) :
    ∃ U : BoundaryTable H D u A,
      (∀ v (e : H.Adj u v), U.col.colour e = T.col.colour e) ∧
      (∀ b, U.col.Missing z b ↔ T.col.Missing z (Equiv.swap c d b)) ∧
      (∀ v (e : H.Adj z v), U.col.colour e = Equiv.swap c d (T.col.colour e)) ∧
      (∀ v w (e : H.Adj v w), T.col.colour e ≠ c → T.col.colour e ≠ d →
         U.col.colour e = T.col.colour e) := by
  classical
  have sep : ¬ (T.col.twoColour c d).Reachable z u := by
    by_cases hca : c ∈ A
    · have hda : d ∉ A := fun h => hcross (iff_of_true hca h)
      exact locked_endpoint_away T hcover hu hz hca hda (.inr ⟨hc,hd⟩)
    · have hda : d ∈ A := by
        by_contra h
        exact hcross (iff_of_false hca h)
      have h := locked_endpoint_away T hcover hu hz hda hca (.inl ⟨hd,hc⟩)
      intro hl
      apply h
      have he : T.col.twoColour c d = T.col.twoColour d c := by
        ext v w
        constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
      exact he ▸ hl
  let U : BoundaryTable H D u A := ⟨T.col.kempeSwap c d z,
    fun b => (T.col.missing_kempeSwap_of_not_reachable c d b z u sep).trans (T.miss b)⟩
  refine ⟨U,fun _ e => T.col.kempeSwap_colour_of_not_reachable c d e sep,
    fun b => T.col.missing_kempeSwap c d b z z SimpleGraph.Reachable.rfl,
    fun _ e => T.col.kempeSwap_colour_of_reachable c d e SimpleGraph.Reachable.rfl,?_⟩
  intro v w e hc' hd'
  by_cases he : (T.col.twoColour c d).Reachable z v
  · exact (T.col.kempeSwap_colour_of_reachable c d e he).trans
      (Equiv.swap_apply_of_ne_of_ne hc' hd')
  · exact T.col.kempeSwap_colour_of_not_reachable c d e he

/-- Free a position without touching two protected positions.
The latter may be a fixed missing middle colour and a token. -/
theorem locked_free_position (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {e f p d : Fin 7} (he : T.col.Missing z e) (hd : T.col.Missing z d)
    (hde : d ≠ e) (hf : ¬ T.col.Missing z f)
    (hpe : p ≠ e) (hpf : p ≠ f) :
    ∃ U : BoundaryTable H D u A,
      U.col.Missing z p ∧ U.col.Missing z e ∧
      (∀ v (l : H.Adj u v), U.col.colour l = T.col.colour l) ∧
      (∀ v (l : H.Adj z v), T.col.colour l = f → U.col.colour l = f) ∧
      (∀ v w (l : H.Adj v w), T.col.colour l = e → U.col.colour l = e) := by
  classical
  by_cases hp : T.col.Missing z p
  · exact ⟨T,hp,he,fun _ _ => rfl,fun _ _ h => h,fun _ _ _ h => h⟩
  have hdf : d ≠ f := fun h => hf (h ▸ hd)
  have hdp : d ≠ p := fun h => hp (h ▸ hd)
  have finish (R : BoundaryTable H D u A) (hR : R.col.Missing z e)
      {b : Fin 7} (hb : R.col.Missing z b) (hbe : b ≠ e) (hbf : b ≠ f)
      (hpR : ¬ R.col.Missing z p) (hcross : ¬ SameSide A p b) :
      ∃ U : BoundaryTable H D u A,
        U.col.Missing z p ∧ U.col.Missing z e ∧
        (∀ v (l : H.Adj u v), U.col.colour l = R.col.colour l) ∧
        (∀ v (l : H.Adj z v), R.col.colour l = f → U.col.colour l = f) ∧
        (∀ v w (l : H.Adj v w), R.col.colour l = e → U.col.colour l = e) := by
    obtain ⟨U,hr,hm,hl,hfix⟩ := locked_slide_cross R hcover hu hz hpR hb hcross
    refine ⟨U,(hm p).2 (by rw [Equiv.swap_apply_left]; exact hb),
      (hm e).2 (by rw [Equiv.swap_apply_of_ne_of_ne hpe.symm hbe.symm]; exact hR),hr,?_,?_⟩
    · intro v l h
      rw [hl v l,h,Equiv.swap_apply_of_ne_of_ne hpf.symm hbf.symm]
    · intro v w l h
      exact (hfix v w l (h.trans_ne hpe.symm) (h.trans_ne hbe.symm)).trans h
  by_cases hs : SameSide A p d
  · obtain ⟨b,hb,hbe,hbf⟩ := side_spare hA (if p ∈ A then (Classical.choose (show ∃ c : Fin 7, c ∉ A from by
          by_contra hn
          push Not at hn
          have hh : A = univ := eq_univ_of_forall hn
          rw [hh,card_univ,Fintype.card_fin] at hA
          omega)) else Classical.choose (show ∃ c : Fin 7, c ∈ A from card_pos.mp (by omega))) e f
    have hbp : ¬ SameSide A p b := by
      unfold SameSide at hb ⊢
      by_cases h : p ∈ A
      · rw [if_pos h] at hb
        have hn := Classical.choose_spec (show ∃ c : Fin 7, c ∉ A from by
          by_contra hn
          push Not at hn
          have hh : A = univ := eq_univ_of_forall hn
          rw [hh,card_univ,Fintype.card_fin] at hA
          omega)
        exact fun h' => hn (hb.mpr (h'.mp h))
      · rw [if_neg h] at hb
        have hh := Classical.choose_spec (show ∃ c : Fin 7, c ∈ A from card_pos.mp (by omega))
        exact fun h' => h (h'.mpr (hb.mp hh))
    by_cases hbm : T.col.Missing z b
    · exact finish T he hbm hbe hbf hp hbp
    · have hbd : ¬ SameSide A b d := fun h => hbp (hs.trans h.symm)
      obtain ⟨R,hr,hm,hl,hfix⟩ := locked_slide_cross T hcover hu hz hbm hd hbd
      have hbp' : b ≠ p := fun h => hbp (h ▸ Iff.rfl)
      have heR := (hm e).2 (by rw [Equiv.swap_apply_of_ne_of_ne hbe.symm hde.symm]; exact he)
      have hpR : ¬ R.col.Missing z p := by
        intro h
        have hh := (hm p).1 h
        rw [Equiv.swap_apply_of_ne_of_ne hbp'.symm hdp.symm] at hh
        exact hp hh
      obtain ⟨U,hpU,heU,hrU,hfU,hefix⟩ :=
        finish R heR ((hm b).2 (by rw [Equiv.swap_apply_left]; exact hd)) hbe hbf hpR hbp
      refine ⟨U,hpU,heU,fun v l => (hrU v l).trans (hr v l),?_,?_⟩
      · intro v l h
        apply hfU v l
        rw [hl v l,h,Equiv.swap_apply_of_ne_of_ne hbf.symm hdf.symm]
      · intro v w l h
        exact hefix v w l ((hfix v w l (h.trans_ne hbe.symm) (h.trans_ne hde.symm)).trans h)
  · exact finish T he hd hde hdf hp hs


theorem locked_slide_token (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) {w : V} (l : H.Adj z w)
    {e f b : Fin 7} (he : T.col.Missing z e) (hf : T.col.colour l = f)
    (hb : T.col.Missing z b) (hbe : b ≠ e) (hcross : ¬ SameSide A f b) :
    ∃ U : BoundaryTable H D u A, Preserves z T U e ∧
      U.col.colour l = b ∧ U.col.Missing z f := by
  have hfe : f ≠ e := fun h => he l (hf.trans h)
  obtain ⟨U,hr,hm,hl,hfix⟩ := locked_slide_cross T hcover hu hz
    (show ¬ T.col.Missing z f from fun h => h l hf) hb hcross
  refine ⟨U,⟨(hm e).2 (by rw [Equiv.swap_apply_of_ne_of_ne hfe.symm hbe.symm]; exact he),
    hr,fun v w j hj => (hfix v w j (hj.trans_ne hfe.symm) (hj.trans_ne hbe.symm)).trans hj⟩,
    by rw [hl w l,hf,Equiv.swap_apply_left],(hm f).2 (by rw [Equiv.swap_apply_left]; exact hb)⟩

/-- Protected token routing on the actual seven-colour root table.
The missing position e and all edges with colour e stay fixed. -/
theorem locked_route_token (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {w : V} (l : H.Adj z w) {e d p : Fin 7}
    (he : T.col.Missing z e) (hd : T.col.Missing z d) (hde : d ≠ e)
    (hpe : p ≠ e) :
    ∃ U : BoundaryTable H D u A, Preserves z T U e ∧
      U.col.colour l = p := by
  classical
  let f := T.col.colour l
  have hf : ¬ T.col.Missing z f := fun h => h l rfl
  have hfe : f ≠ e := fun h => he l h
  by_cases hpf : p = f
  · exact ⟨T,⟨he,fun _ _ => rfl,fun _ _ _ h => h⟩,hpf.symm⟩
  obtain ⟨R,hpR,heR,hr,hfR,hfixR⟩ :=
    locked_free_position T hcover hu hz hA he hd hde hf hpe hpf
  have hR : Preserves z T R e := ⟨heR,hr,hfixR⟩
  have hfR' := hfR w l rfl
  by_cases hsame : SameSide A f p
  · have hop : ∃ c : Fin 7, ¬ SameSide A f c := by
      by_cases h : f ∈ A
      · obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
          (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
        exact ⟨c,fun hh => hc (hh.mp h)⟩
      · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨c,fun hh => h (hh.mpr hc)⟩
    obtain ⟨c,hc⟩ := hop
    obtain ⟨b,hb,hbe,_⟩ := side_spare hA c e p
    have hfb : ¬ SameSide A f b := fun h => hc (h.trans hb.symm)
    have hbf : b ≠ f := fun h => hfb (h ▸ Iff.rfl)
    obtain ⟨S,hbS,heS,hs,hfS,hfixS⟩ := locked_free_position R hcover hu hz hA
      heR hpR hpe (fun h => h l hfR') hbe hbf
    have hS : Preserves z R S e := ⟨heS,hs,hfixS⟩
    obtain ⟨W,hW,hlW,hfW⟩ := locked_slide_token S hcover hu hz l heS (hfS w l hfR') hbS hbe hfb
    have hpb : p ≠ b := fun h => hfb (h.symm ▸ hsame)
    obtain ⟨K,hpK,heK,hk,hbK,hfixK⟩ := locked_free_position W hcover hu hz hA
      hW.1 hfW hfe (fun h => h l hlW) hpe hpb
    have hK : Preserves z W K e := ⟨heK,hk,hfixK⟩
    have hbp : ¬ SameSide A b p := fun h => hfb (hsame.trans h.symm)
    obtain ⟨U,hU,hlU,_⟩ := locked_slide_token K hcover hu hz l heK (hbK w l hlW) hpK hpe hbp
    exact ⟨U,hR.trans (hS.trans (hW.trans (hK.trans hU))),hlU⟩
  · obtain ⟨U,hU,hlU,_⟩ := locked_slide_token R hcover hu hz l heR hfR' hpR hpe hsame
    exact ⟨U,hR.trans hU,hlU⟩


theorem locked_cross_away (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) {c d : Fin 7}
    (hc : ¬ T.col.Missing z c) (hd : T.col.Missing z d)
    (hcross : ¬ SameSide A c d) : ¬ (T.col.twoColour c d).Reachable z u := by
  by_cases hca : c ∈ A
  · exact locked_endpoint_away T hcover hu hz hca (fun h => hcross (iff_of_true hca h)) (.inr ⟨hc,hd⟩)
  · have hda : d ∈ A := by
      by_contra h
      exact hcross (iff_of_false hca h)
    have h := locked_endpoint_away T hcover hu hz hda hca (.inl ⟨hd,hc⟩)
    intro hl
    apply h
    have he : T.col.twoColour c d = T.col.twoColour d c := by
      ext v w
      constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
    exact he ▸ hl

theorem locked_middle_missing_complement (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card)
    (he : T.col.colour l₂ ∉ A) : ¬ T.col.Missing z (T.col.colour l₂) := by
  classical
  intro hm
  let e := T.col.colour l₂
  let p := T.col.colour l₁
  have hp := stem_mem T l₁
  obtain ⟨d,hd,hdm⟩ := other_missing T hVac e
  obtain ⟨U,hU,hpU⟩ := locked_route_token T hcover hu hz hA l₃ hm hdm hd
    (fun h => he (h ▸ hp))
  have hp1 := hU.2.1 v l₁
  have he2 := hU.2.2 v w l₂ rfl
  have hsep := locked_endpoint_away U hcover hu hz hp he
    (.inr ⟨fun h => h l₃ hpU,hU.1⟩)
  have h₁ : (U.col.twoColour p e).Adj u v := ⟨l₁,.inl hp1⟩
  have h₂ : (U.col.twoColour p e).Adj v w := ⟨l₂,.inr he2⟩
  have h₃ : (U.col.twoColour p e).Adj z w := ⟨l₃,.inl hpU⟩
  exact hsep (h₃.reachable.trans (h₂.reachable.symm.trans h₁.reachable.symm))

/-- Missing colour cardinality is fixed by the actual graph. -/
theorem locked_middle_not_missing (T : BoundaryTable H D u A)
    (hcover : RootSeparation H D u) (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card) :
    ¬ T.col.Missing z (T.col.colour l₂) := by
  classical
  intro hm
  let e := T.col.colour l₂
  by_cases he : e ∈ A
  · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
    obtain ⟨d,hd,hdm⟩ := other_missing T hVac e
    have hbe : b ≠ e := fun h => hb (h.symm ▸ he)
    obtain ⟨U,hU,hbU⟩ := locked_route_token T hcover hu hz hA l₃ hm hdm hd hbe
    have hsep := locked_cross_away U hcover hu hz (show ¬ U.col.Missing z b from fun h => h l₃ hbU)
      hU.1 (fun h => hb (h.mpr he))
    let W : BoundaryTable H D u A := ⟨U.col.kempeSwap b e z,
      fun c => (U.col.missing_kempeSwap_of_not_reachable b e c z u hsep).trans (U.miss c)⟩
    have h₃ : (U.col.twoColour b e).Adj z w := ⟨l₃,.inl hbU⟩
    have h₂ : (U.col.twoColour b e).Adj v w := ⟨l₂,.inr (hU.2.2 v w l₂ rfl)⟩
    have hmid : W.col.colour l₂ = b := by
      change (U.col.kempeSwap b e z).colour l₂ = b
      rw [U.col.kempeSwap_colour_of_reachable b e l₂ (h₃.reachable.trans h₂.reachable.symm),
        hU.2.2 v w l₂ rfl,Equiv.swap_apply_right]
    have hmb : W.col.Missing z b :=
      (U.col.missing_kempeSwap b e b z z SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hU.1)
    have hVW : 2 ≤ (W.col.retainedMissing univ z).card := vacancy_card_eq T W ▸ hVac
    exact locked_middle_missing_complement W hcover hu hz hA l₁ l₂ l₃ hVW
      (hmid.symm ▸ hb) (hmid.symm ▸ hmb)
  · exact locked_middle_missing_complement T hcover hu hz hA l₁ l₂ l₃ hVac he hm


theorem locked_vacate_colour (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    (p d : Fin 7) (hd : T.col.Missing z d) :
    ∃ U : BoundaryTable H D u A, U.col.Missing z p ∧
      ∀ v (l : H.Adj u v), U.col.colour l = T.col.colour l := by
  classical
  by_cases hp : T.col.Missing z p
  · exact ⟨T,hp,fun _ _ => rfl⟩
  by_cases hcross : ¬ SameSide A p d
  · obtain ⟨U,hr,hm,_,_⟩ := locked_slide_cross T hcover hu hz hp hd hcross
    exact ⟨U,(hm p).2 (by rw [Equiv.swap_apply_left]; exact hd),hr⟩
  have hs : SameSide A p d := not_not.mp hcross
  have hop : ∃ b : Fin 7, ¬ SameSide A p b := by
    by_cases h : p ∈ A
    · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
        (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
      exact ⟨b,fun h' => hb (h'.mp h)⟩
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨b,fun h' => h (h'.mpr hb)⟩
  obtain ⟨b,hb⟩ := hop
  have finish (R : BoundaryTable H D u A) (hpR : ¬ R.col.Missing z p)
      (hbR : R.col.Missing z b) :
      ∃ U : BoundaryTable H D u A, U.col.Missing z p ∧
        ∀ v (l : H.Adj u v), U.col.colour l = R.col.colour l := by
    obtain ⟨U,hr,hm,_,_⟩ := locked_slide_cross R hcover hu hz hpR hbR hb
    exact ⟨U,(hm p).2 (by rw [Equiv.swap_apply_left]; exact hbR),hr⟩
  by_cases hbm : T.col.Missing z b
  · exact finish T hp hbm
  have hbd : ¬ SameSide A b d := fun h => hb (hs.trans h.symm)
  have hbp : b ≠ p := fun h => hb (h ▸ Iff.rfl)
  have hdp : d ≠ p := fun h => hp (h ▸ hd)
  obtain ⟨R,hr,hm,_,_⟩ := locked_slide_cross T hcover hu hz hbm hd hbd
  have hpR : ¬ R.col.Missing z p := by
    intro h
    have h' := (hm p).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hbp.symm hdp.symm] at h'
    exact hp h'
  obtain ⟨U,hpU,hrU⟩ := finish R hpR ((hm b).2 (by rw [Equiv.swap_apply_left]; exact hd))
  exact ⟨U,hpU,fun v l => (hrU v l).trans (hr v l)⟩

/-- Once the first colour is vacant and the middle colour is in
the root's missing palette, the root component protects that
middle edge and yields the final contradiction. -/
theorem locked_finish_three_path (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card)
    (hp : T.col.Missing z (T.col.colour l₁)) (he : T.col.colour l₂ ∉ A) : False := by
  classical
  let p := T.col.colour l₁
  let e := T.col.colour l₂
  have hpA := stem_mem T l₁
  have hep : ¬ T.col.Missing z e := locked_middle_not_missing T hcover hu hz hA l₁ l₂ l₃ hVac
  have sep := locked_cross_away T hcover hu hz hep hp (fun h => he (h.mpr hpA))
  let U : BoundaryTable H D u A := ⟨T.col.kempeSwap e p z,
    fun c => (T.col.missing_kempeSwap_of_not_reachable e p c z u sep).trans (T.miss c)⟩
  have h₁ : (T.col.twoColour e p).Adj u v := ⟨l₁,.inr rfl⟩
  have hv : ¬ (T.col.twoColour e p).Reachable z v := fun h => sep (h.trans h₁.reachable.symm)
  have hmid : U.col.colour l₂ = e := T.col.kempeSwap_colour_of_not_reachable e p l₂ hv
  have hm : U.col.Missing z e :=
    (T.col.missing_kempeSwap e p e z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hp)
  exact locked_middle_not_missing U hcover hu hz hA l₁ l₂ l₃ (vacancy_card_eq T U ▸ hVac)
    (hmid.symm ▸ hm)

/-- R66 three-edge palette boundary, at a root with exactly three
missing colours and an exterior endpoint with at least two.
No abstract path-exchange premise is left. -/
theorem locked_three_edge_no_two_missing (T : BoundaryTable H D u A) (hcover : RootSeparation H D u)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card) : False := by
  classical
  let p := T.col.colour l₁
  obtain ⟨d,_,hd⟩ := other_missing T hVac p
  obtain ⟨R,hpR,hr⟩ := locked_vacate_colour T hcover hu hz hA p d hd
  have hVR : 2 ≤ (R.col.retainedMissing univ z).card := vacancy_card_eq T R ▸ hVac
  have hpa : p ∈ A := stem_mem T l₁
  have hfirst : R.col.colour l₁ = p := hr v l₁
  by_cases heR : R.col.colour l₂ ∈ A
  · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
    obtain ⟨d',hd',hdm'⟩ := other_missing R hVR p
    have hmidR := locked_middle_not_missing R hcover hu hz hA l₁ l₂ l₃ hVR
    obtain ⟨S,hbS,hpS,hs,_,_⟩ := locked_free_position R hcover hu hz hA hpR hdm' hd' hmidR
      (show b ≠ p from fun h => hb (h.symm ▸ hpa))
      (show b ≠ R.col.colour l₂ from fun h => hb (h.symm ▸ heR))
    have hVS : 2 ≤ (S.col.retainedMissing univ z).card := vacancy_card_eq R S ▸ hVR
    have hfirstS : S.col.colour l₁ = p := (hs v l₁).trans hfirst
    by_cases heS : S.col.colour l₂ ∈ A
    · let e := S.col.colour l₂
      have hep := locked_middle_not_missing S hcover hu hz hA l₁ l₂ l₃ hVS
      have sep := locked_cross_away S hcover hu hz hep hbS (fun h => hb (h.mp heS))
      let U : BoundaryTable H D u A := ⟨S.col.kempeSwap e b z,
        fun c => (S.col.missing_kempeSwap_of_not_reachable e b c z u sep).trans (S.miss c)⟩
      have hVU : 2 ≤ (U.col.retainedMissing univ z).card := vacancy_card_eq S U ▸ hVS
      have hEm : U.col.Missing z e :=
        (S.col.missing_kempeSwap e b e z z SimpleGraph.Reachable.rfl).2
          (by rw [Equiv.swap_apply_left]; exact hbS)
      have hmid : U.col.colour l₂ = b := by
        by_cases hl : (S.col.twoColour e b).Reachable z v
        · change (S.col.kempeSwap e b z).colour l₂ = b
          rw [S.col.kempeSwap_colour_of_reachable e b l₂ hl,Equiv.swap_apply_left]
        · have hh : U.col.colour l₂ = e := S.col.kempeSwap_colour_of_not_reachable e b l₂ hl
          exact False.elim (locked_middle_not_missing U hcover hu hz hA l₁ l₂ l₃ hVU (hh.symm ▸ hEm))
      have hpe : p ≠ e := fun h => hep (show S.col.Missing z e from h ▸ hpS)
      have hpb : p ≠ b := fun h => hb (h ▸ hpa)
      have hpU : U.col.Missing z p :=
        (S.col.missing_kempeSwap e b p z z SimpleGraph.Reachable.rfl).2
          (by rw [Equiv.swap_apply_of_ne_of_ne hpe hpb]; exact hpS)
      have hfirstU : U.col.colour l₁ = p :=
        (S.col.kempeSwap_colour_of_not_reachable e b l₁ sep).trans hfirstS
      exact locked_finish_three_path U hcover hu hz hA l₁ l₂ l₃ hVU (hfirstU.symm ▸ hpU) (hmid.symm ▸ hb)
    · exact locked_finish_three_path S hcover hu hz hA l₁ l₂ l₃ hVS (hfirstS.symm ▸ hpS) heS
  · exact locked_finish_three_path R hcover hu hz hA l₁ l₂ l₃ hVR (hfirst.symm ▸ hpR) heR

end Main7A2.AuditSpecial.LockedBoundary
#print axioms Main7A2.AuditSpecial.LockedBoundary.locked_endpoint_away
#print axioms Main7A2.AuditSpecial.LockedBoundary.locked_adjacent_no_missing
#print axioms Main7A2.AuditSpecial.LockedBoundary.locked_tight_path_no_missing
#print axioms Main7A2.AuditSpecial.LockedBoundary.locked_three_edge_no_two_missing
