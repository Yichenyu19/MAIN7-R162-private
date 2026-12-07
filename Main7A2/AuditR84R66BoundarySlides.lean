import Main7A2.AuditR83R66MinFiveTerminals
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

/-- The root's actual present palette, or its complement,
chosen as the side containing c. -/
def SameSide (A : Finset (Fin 7)) (c d : Fin 7) : Prop := (c ∈ A ↔ d ∈ A)

theorem same_trans {a b c : Fin 7} (h : SameSide A a b) (h' : SameSide A b c) :
    SameSide A a c := h.trans h'

theorem side_spare (hA : A.card = 4) (c e f : Fin 7) :
    ∃ d, SameSide A c d ∧ d ≠ e ∧ d ≠ f := by
  classical
  let B := if c ∈ A then A else univ \ A
  have hB : 3 ≤ B.card := by
    dsimp [B]
    split_ifs
    · omega
    · rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,hA]
  have hpair : ({e,f}:Finset (Fin 7)).card ≤ 2 := by
    have hh := card_insert_le e ({f}:Finset (Fin 7))
    simpa using hh
  obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e,f}:Finset (Fin 7)).card < B.card by omega)
  have hside : SameSide A c d := by
    unfold SameSide
    by_cases hc : c ∈ A
    · exact iff_of_true hc (by simpa [B,hc] using hd)
    · exact iff_of_false hc (by simpa [B,hc] using hd)
  exact ⟨d,hside,fun he => hn (by simp [he]),fun he => hn (by simp [he])⟩

/-- A single physical cross-palette vacancy slide. In addition to
the root star, every edge with an uninvolved colour stays fixed. -/
theorem slide_cross (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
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
      exact endpoint_away T hcover hu hz hca hda (.inr ⟨hc,hd⟩)
    · have hda : d ∈ A := by
        by_contra h
        exact hcross (iff_of_false hca h)
      have h := endpoint_away T hcover hu hz hda hca (.inl ⟨hd,hc⟩)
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
theorem free_position (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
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
    obtain ⟨U,hr,hm,hl,hfix⟩ := slide_cross R hcover hu hz hpR hb hcross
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
      obtain ⟨R,hr,hm,hl,hfix⟩ := slide_cross T hcover hu hz hbm hd hbd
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

end Main7A2.AuditSpecial.PaletteBoundary
#print axioms Main7A2.AuditSpecial.PaletteBoundary.slide_cross
#print axioms Main7A2.AuditSpecial.PaletteBoundary.free_position
