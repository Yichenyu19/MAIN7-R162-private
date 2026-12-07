import Main7.ColourClassGlue
import Main7.EdgeColoring

namespace Main7

variable {V : Type*}

/-- 若保留边可用指定颜色范围重染，而其余边已有范围之外的色表，则恢复整图。 -/
theorem hasKColouring_of_complementary_palettes
    {G H K : SimpleGraph V} {n : ℕ} (palette : Fin n → Prop)
    (cover : ∀ {v w}, G.Adj v w → H.Adj v w ∨ K.Adj v w)
    (recoloured : ProperEdgeColouring H n) (frozen : ProperEdgeColouring K n)
    (recoloured_in : ∀ {v w} (h : H.Adj v w), palette (recoloured.colour h))
    (frozen_out : ∀ {v w} (h : K.Adj v w), ¬ palette (frozen.colour h)) :
    HasKColouring G n := by
  have fromFrozen : ∀ {v w}, G.Adj v w → ¬ H.Adj v w → K.Adj v w :=
    fun h hk ↦ (cover h).resolve_left hk
  obtain ⟨colour, hsymm, hproper⟩ := colourClassGlue G.Adj H.Adj palette
    (fun h ↦ h.symm) (fun h ↦ h.symm)
    (fun _ hk ↦ recoloured.colour hk)
    (fun h hk ↦ frozen.colour (fromFrozen h hk))
    (fun _ hk ↦ recoloured.symmetric hk)
    (fun h hk ↦ frozen.symmetric (fromFrozen h hk))
    (fun _ _ hw hz hne ↦ recoloured.proper hw hz hne)
    (fun hw hz hkw hkz hne ↦ frozen.proper (fromFrozen hw hkw) (fromFrozen hz hkz) hne)
    (fun _ hk ↦ recoloured_in hk)
    (fun h hk ↦ frozen_out (fromFrozen h hk))
  refine ⟨{ colour := fun {v w} h ↦ @colour v w h, symmetric := ?_, proper := ?_ }⟩
  · intro v w h
    exact @hsymm v w h
  · intro v w z hw hz hne
    exact @hproper v w z hw hz hne

end Main7

