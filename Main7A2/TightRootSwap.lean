import Main7A2.TightRootFullPath
open Main7 Finset
namespace Main7A2.TightPalette
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {A : Finset (Fin k)}

/-- Complementary root swap. The actual third endpoint and its star
are untouched; the root palettes are exchanged, not artificially fixed. -/
theorem root_swap_away (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) {t : V} (htx : t ≠ x) (hty : t ≠ y)
    {a b : Fin k} (ha : a ∈ A) (hb : b ∉ A)
    (ht : (T.col.Missing t a ∧ ¬ T.col.Missing t b) ∨
      (¬ T.col.Missing t a ∧ T.col.Missing t b)) :
    ∃ B : Finset (Fin k), ∃ U : Table G x y k B,
      (∀ c, c ∈ B ↔ Equiv.swap a b c ∈ A) ∧
      (∀ c, U.col.Missing t c ↔ T.col.Missing t c) ∧
      (∀ v (e : (FanRoot G x y).Adj t v), U.col.colour e = T.col.colour e) ∧
      (∀ u v (e : (FanRoot G x y).Adj u v),
        T.col.colour e ≠ a → T.col.colour e ≠ b → U.col.colour e = T.col.colour e) ∧
      (∀ u v (e : (FanRoot G x y).Adj u v),
        (T.col.twoColour a b).Reachable t u → U.col.colour e = T.col.colour e) := by
  classical
  have endpoint {v : V} (hm : T.col.Missing v a) (hp : ¬ T.col.Missing v b) :
      ∃! w, (T.col.twoColour a b).Adj v w := by
    obtain ⟨w,e,he⟩ := T.col.exists_colour_of_not_missing hp
    refine ⟨w,⟨e,.inr he⟩,?_⟩
    rintro u ⟨f,hf | hf⟩
    · exact (hm f hf).elim
    · by_contra hn
      exact T.col.proper f e hn (hf.trans he.symm)
  have endpoint' {v : V} (hp : ¬ T.col.Missing v a) (hm : T.col.Missing v b) :
      ∃! w, (T.col.twoColour a b).Adj v w := by
    obtain ⟨w,e,he⟩ := T.col.exists_colour_of_not_missing hp
    refine ⟨w,⟨e,.inl he⟩,?_⟩
    rintro u ⟨f,hf | hf⟩
    · by_contra hn
      exact T.col.proper f e hn (hf.trans he.symm)
    · exact (hm f hf).elim
  have hX := endpoint ((T.missX a).2 ha) (fun h => hb ((T.missX b).1 h))
  have hY := endpoint' (fun h => (T.missY a).1 h ha) ((T.missY b).2 hb)
  have hT : ∃! w, (T.col.twoColour a b).Adj t w := by
    rcases ht with h | h
    · exact endpoint h.1 h.2
    · exact endpoint' h.1 h.2
  have hl := root_link T hG ha hb
  have hsep := T.col.three_kempe_ends_separate hxy htx.symm hty.symm hX hY hT hl
  let B := A.map (Equiv.swap a b).toEmbedding
  have hB (c : Fin k) : c ∈ B ↔ Equiv.swap a b c ∈ A := by
    simp only [B,mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    · intro hc
      exact ⟨Equiv.swap a b c,hc,by simp⟩
  let U : Table G x y k B :=
    ⟨T.col.kempeSwap a b x,
      fun c => (T.col.missing_kempeSwap a b c x x SimpleGraph.Reachable.rfl).trans
        ((T.missX _).trans (hB c).symm),
      fun c => (T.col.missing_kempeSwap a b c x y hl).trans
        ((T.missY _).trans (not_congr (hB c).symm))⟩
  refine ⟨B,U,hB,?_,?_,?_,?_⟩
  · exact fun c => T.col.missing_kempeSwap_of_not_reachable a b c x t hsep
  · exact fun v e => T.col.kempeSwap_colour_of_not_reachable a b e hsep
  · intro u v e hna hnb
    by_cases h : (T.col.twoColour a b).Reachable x u
    · change (T.col.kempeSwap a b x).colour e = T.col.colour e
      rw [T.col.kempeSwap_colour_of_reachable a b e h,Equiv.swap_apply_of_ne_of_ne hna hnb]
    · exact T.col.kempeSwap_colour_of_not_reachable a b e h
  · intro u v e h
    exact T.col.kempeSwap_colour_of_not_reachable a b e (fun hh => hsep (hh.trans h.symm))

end Main7A2.TightPalette
