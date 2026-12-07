namespace Main7

universe u

variable {V : Type u}

/-- 在保留边和冻结边上使用互斥的颜色范围，可以把两张正常色表逐边拼接。 -/
theorem colourClassGlue {n : Nat} (adj keep : V → V → Prop) (palette : Fin n → Prop)
    (adj_symm : ∀ {v w}, adj v w → adj w v)
    (keep_symm : ∀ {v w}, keep v w → keep w v)
    (recoloured : ∀ {v w}, adj v w → keep v w → Fin n)
    (frozen : ∀ {v w}, adj v w → ¬ keep v w → Fin n)
    (recoloured_symm : ∀ {v w} (h : adj v w) (hk : keep v w),
      recoloured h hk = recoloured (adj_symm h) (keep_symm hk))
    (frozen_symm : ∀ {v w} (h : adj v w) (hk : ¬ keep v w),
      frozen h hk = frozen (adj_symm h) (fun hr ↦ hk (keep_symm hr)))
    (recoloured_proper : ∀ {v w z} (hw : adj v w) (hz : adj v z)
      (hkw : keep v w) (hkz : keep v z), w ≠ z → recoloured hw hkw ≠ recoloured hz hkz)
    (frozen_proper : ∀ {v w z} (hw : adj v w) (hz : adj v z)
      (hkw : ¬ keep v w) (hkz : ¬ keep v z), w ≠ z → frozen hw hkw ≠ frozen hz hkz)
    (recoloured_in : ∀ {v w} (h : adj v w) (hk : keep v w), palette (recoloured h hk))
    (frozen_out : ∀ {v w} (h : adj v w) (hk : ¬ keep v w), ¬ palette (frozen h hk)) :
    ∃ colour : (∀ {v w}, adj v w → Fin n),
      (∀ {v w} (h : adj v w), colour h = colour (adj_symm h)) ∧
      (∀ {v w z} (hw : adj v w) (hz : adj v z), w ≠ z → colour hw ≠ colour hz) := by
  classical
  let colour : ∀ {v w}, adj v w → Fin n :=
    fun {v w} h ↦ if hk : keep v w then recoloured h hk else frozen h hk
  refine ⟨colour, ?_, ?_⟩
  · intro v w h
    by_cases hk : keep v w
    · have hr : keep w v := keep_symm hk
      simpa [colour, hk, hr] using recoloured_symm h hk
    · have hr : ¬ keep w v := fun hrev ↦ hk (keep_symm hrev)
      simpa [colour, hk, hr] using frozen_symm h hk
  · intro v w z hw hz hne
    by_cases hkw : keep v w
    · by_cases hkz : keep v z
      · simpa [colour, hkw, hkz] using recoloured_proper hw hz hkw hkz hne
      · have hsep : recoloured hw hkw ≠ frozen hz hkz := by
          intro heq
          exact frozen_out hz hkz (heq ▸ recoloured_in hw hkw)
        simpa [colour, hkw, hkz] using hsep
    · by_cases hkz : keep v z
      · have hsep : frozen hw hkw ≠ recoloured hz hkz := by
          intro heq
          exact frozen_out hw hkw (heq.symm ▸ recoloured_in hz hkz)
        simpa [colour, hkw, hkz] using hsep
      · simpa [colour, hkw, hkz] using frozen_proper hw hz hkw hkz hne

end Main7

