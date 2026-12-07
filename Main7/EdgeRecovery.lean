import Main7.Kempe

namespace Main7.ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private theorem same_pair_of_fixed_left {v w u : V} (h : s(v, w) = s(v, u)) : w = u := by
  rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (v, u))).mp h with h | h
  · exact congrArg Prod.snd h
  · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)

private theorem left_mem_of_pair_eq {v w a b : V} (h : s(v, w) = s(a, b)) :
    v = a ∨ v = b := by
  rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (a, b))).mp h with h | h
  · exact .inl (congrArg Prod.fst h)
  · exact .inr (congrArg Prod.fst h)

/-- 当同一真颜色在实际根边的两端都缺失时，补回该边，原已着色边保持。 -/
noncomputable def restoreEdge {a b : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(a, b)} : Set (Sym2 V))) k) (c : Fin k)
    (ha : φ.Missing a c) (hb : φ.Missing b c) : ProperEdgeColouring G k := by
  classical
  let color : EdgeColour G k := fun {v w} he ↦
    if hm : s(v, w) = s(a, b) then c
    else φ.colour (SimpleGraph.deleteEdges_adj.mpr ⟨he, fun hz ↦ hm (Set.mem_singleton_iff.mp hz)⟩)
  refine { colour := color, symmetric := ?_, proper := ?_ }
  · intro v w h
    have hs : s(v, w) = s(w, v) := (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (w, v))).mpr (.inr rfl)
    unfold color
    by_cases hn : s(v, w) = s(a, b)
    · simp [hn, hs.symm.trans hn]
    · have hns : s(w, v) ≠ s(a, b) := fun eq ↦ hn (hs.trans eq)
      simpa [hn, hns] using φ.symmetric (SimpleGraph.deleteEdges_adj.mpr
        ⟨h, fun hz ↦ hn (Set.mem_singleton_iff.mp hz)⟩)
  · intro v w z hw hz hne
    by_cases hw' : s(v, w) = s(a, b)
    · by_cases hz' : s(v, z) = s(a, b)
      · exact False.elim (hne (same_pair_of_fixed_left (hw'.trans hz'.symm)))
      · have hz0 : (G.deleteEdges ({s(a, b)} : Set (Sym2 V))).Adj v z :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hz, fun h ↦ hz' (Set.mem_singleton_iff.mp h)⟩
        have hmissing : φ.colour hz0 ≠ c := by
          rcases left_mem_of_pair_eq hw' with hv | hv
          · subst v
            exact ha hz0
          · subst v
            exact hb hz0
        simpa only [color, dite_eq_left hw', dite_eq_right hz'] using hmissing.symm
    · have hw0 : (G.deleteEdges ({s(a, b)} : Set (Sym2 V))).Adj v w :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hw, fun h ↦ hw' (Set.mem_singleton_iff.mp h)⟩
      by_cases hz' : s(v, z) = s(a, b)
      · have hmissing : φ.colour hw0 ≠ c := by
          rcases left_mem_of_pair_eq hz' with hv | hv
          · subst v
            exact ha hw0
          · subst v
            exact hb hw0
        simpa only [color, dite_eq_right hw', dite_eq_left hz'] using hmissing
      · exact by
          simpa only [color, dite_eq_right hw', dite_eq_right hz'] using φ.proper hw0
            (SimpleGraph.deleteEdges_adj.mpr
              ⟨hz, fun h ↦ hz' (Set.mem_singleton_iff.mp h)⟩) hne

theorem restoreEdge_colour_on_root {a b : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(a, b)} : Set (Sym2 V))) k)
    (c : Fin k) (ha : φ.Missing a c) (hb : φ.Missing b c) (h : G.Adj a b) :
    (φ.restoreEdge c ha hb).colour h = c := by
  classical
  simp [restoreEdge]

theorem restoreEdge_colour_on_retained {a b v w : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(a, b)} : Set (Sym2 V))) k)
    (c : Fin k) (ha : φ.Missing a c) (hb : φ.Missing b c)
    (h : (G.deleteEdges ({s(a, b)} : Set (Sym2 V))).Adj v w) :
    (φ.restoreEdge c ha hb).colour (SimpleGraph.deleteEdges_adj.mp h).1 = φ.colour h := by
  classical
  have hne : s(v, w) ≠ s(a, b) := fun eq ↦
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr eq)
  simp only [restoreEdge, dite_eq_right hne]

private theorem removedAdj {D : Set (Sym2 V)} {v w : V} (h : G.Adj v w)
    (hkeep : ¬ (G.deleteEdges D).Adj v w) : (G.deleteEdges Dᶜ).Adj v w :=
  SimpleGraph.deleteEdges_adj.mpr ⟨h, fun hn ↦
    hkeep (SimpleGraph.deleteEdges_adj.mpr ⟨h, hn⟩)⟩

/-- 用实际删去边上的正常色表复原。每条新边的颜色须在保留边色表中缺失于其端点。 -/
noncomputable def restoreEdges {D : Set (Sym2 V)}
    (φ : ProperEdgeColouring (G.deleteEdges D) k)
    (χ : ProperEdgeColouring (G.deleteEdges Dᶜ) k)
    (hmissing : ∀ {v w : V} (h : (G.deleteEdges Dᶜ).Adj v w),
      φ.Missing v (χ.colour h)) : ProperEdgeColouring G k := by
  classical
  let color : EdgeColour G k := fun {v w} h ↦
    if hkeep : (G.deleteEdges D).Adj v w then φ.colour hkeep
    else χ.colour (removedAdj h hkeep)
  refine { colour := color, symmetric := ?_, proper := ?_ }
  · intro v w h
    by_cases hkeep : (G.deleteEdges D).Adj v w
    · simpa only [color, dite_eq_left hkeep, dite_eq_left hkeep.symm] using φ.symmetric hkeep
    · have hrev : ¬ (G.deleteEdges D).Adj w v := fun hr ↦ hkeep hr.symm
      simpa only [color, dite_eq_right hkeep, dite_eq_right hrev] using
        χ.symmetric (removedAdj h hkeep)
  · intro v w z hw hz hne
    by_cases hkw : (G.deleteEdges D).Adj v w <;> by_cases hkz : (G.deleteEdges D).Adj v z
    · simpa only [color, dite_eq_left hkw, dite_eq_left hkz] using φ.proper hkw hkz hne
    · simpa only [color, dite_eq_left hkw, dite_eq_right hkz] using hmissing (removedAdj hz hkz) hkw
    · simpa only [color, dite_eq_right hkw, dite_eq_left hkz] using
        (hmissing (removedAdj hw hkw) hkz).symm
    · simpa only [color, dite_eq_right hkw, dite_eq_right hkz] using
        χ.proper (removedAdj hw hkw) (removedAdj hz hkz) hne

theorem restoreEdges_colour_on_retained {D : Set (Sym2 V)}
    (φ : ProperEdgeColouring (G.deleteEdges D) k)
    (χ : ProperEdgeColouring (G.deleteEdges Dᶜ) k)
    (hmissing : ∀ {v w : V} (h : (G.deleteEdges Dᶜ).Adj v w),
      φ.Missing v (χ.colour h))
    {v w : V} (h : (G.deleteEdges D).Adj v w) :
    (φ.restoreEdges χ hmissing).colour (SimpleGraph.deleteEdges_adj.mp h).1 = φ.colour h := by
  classical
  simp only [restoreEdges, dite_eq_left h]

theorem restoreEdges_colour_on_removed {D : Set (Sym2 V)}
    (φ : ProperEdgeColouring (G.deleteEdges D) k)
    (χ : ProperEdgeColouring (G.deleteEdges Dᶜ) k)
    (hmissing : ∀ {v w : V} (h : (G.deleteEdges Dᶜ).Adj v w),
      φ.Missing v (χ.colour h))
    {v w : V} (h : (G.deleteEdges Dᶜ).Adj v w) :
    (φ.restoreEdges χ hmissing).colour (SimpleGraph.deleteEdges_adj.mp h).1 = χ.colour h := by
  classical
  have hn : ¬ (G.deleteEdges D).Adj v w := fun hk ↦
    (SimpleGraph.deleteEdges_adj.mp h).2 (SimpleGraph.deleteEdges_adj.mp hk).2
  simp only [restoreEdges, dite_eq_right hn]

/-- 真根的两种缺色在实际删边图中由同一个完整 Kempe 分量连接。 -/
theorem reachable_missing_of_uncolourable {a b : V}
    (φ : ProperEdgeColouring (G.deleteEdges ({s(a, b)} : Set (Sym2 V))) k)
    (hG : ¬ HasKColouring G k) (p q : Fin k)
    (ha : φ.Missing a p) (hb : φ.Missing b q) :
    (φ.twoColour p q).Reachable a b := by
  by_contra hb'
  let ψ := φ.kempeSwap p q a
  have hrs : (φ.twoColour p q).Reachable a a := SimpleGraph.Reachable.rfl
  have hma : ψ.Missing a q := (φ.missing_kempeSwap p q q a a hrs).2 (by simpa using ha)
  have hmb : ψ.Missing b q := (φ.missing_kempeSwap_of_not_reachable p q q a b hb').2 hb
  exact hG ⟨ψ.restoreEdge q hma hmb⟩


end Main7.ProperEdgeColouring





