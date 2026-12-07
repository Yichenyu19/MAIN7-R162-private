import Main7A2.TripleSelection

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

def TerminalLegs.flip {u : V} (U : TerminalLegs H u) : TerminalLegs H u where
  first := U.second
  second := U.first
  e₁ := U.e₂
  e₂ := U.e₁
  distinct := U.distinct.symm
  exhaustive w h := (U.exhaustive w h).symm

@[simp] theorem TerminalLegs.flip_selected {u : V} (U : TerminalLegs H u)
    {k : ℕ} (φ : ProperEdgeColouring H k) :
    U.flip.selected φ = U.other φ := rfl

@[simp] theorem TerminalLegs.flip_other {u : V} (U : TerminalLegs H u)
    {k : ℕ} (φ : ProperEdgeColouring H k) :
    U.flip.other φ = U.selected φ := rfl

/-- The pairwise crossing conditions force the unselected colour at each
of three distinct selections to be one of the other two selections. -/
theorem three_cross_other {C : Type*} (a b c x y z : C)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : x = b ∨ y = a) (h2 : x = c ∨ z = a) (h3 : y = c ∨ z = b) :
    x = b ∨ x = c := by
  by_cases hxb : x = b
  · exact Or.inl hxb
  by_cases hxc : x = c
  · exact Or.inr hxc
  have hya := h1.resolve_left hxb
  have hza := h2.resolve_left hxc
  rcases h3 with h | h
  · exact False.elim (hac (hya.symm.trans h))
  · exact False.elim (hab (hza.symm.trans h))

theorem cross_other {u v : V} (U : TerminalLegs H u) (W : TerminalLegs H v)
    (cross : CrossRule U W) (φ : ProperEdgeColouring H 7)
    (hne : U.selected φ ≠ W.selected φ) :
    U.other φ = W.selected φ ∨ W.other φ = U.selected φ := by
  classical
  by_contra h
  have h1 : U.other φ ≠ W.selected φ := fun e => h (Or.inl e)
  have h2 : W.other φ ≠ U.selected φ := fun e => h (Or.inr e)
  exact cross φ ((W.missing_iff φ _).2 ⟨hne.symm,h2⟩)
    ((U.missing_iff φ _).2 ⟨hne,h1⟩)

/-- In a single rooted graph, a donor with three nonroot terminals cannot
have both physical legs available at the first of them. All five crossing
contracts arise by choosing actual parent incidences in the same graph. -/
theorem no_double_among_three_nonroot {u v z : V}
    (U : TerminalLegs H u) (W : TerminalLegs H v) (Z : TerminalLegs H z)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (cUV : CrossRule U W) (cUZ : CrossRule U Z) (cVZ : CrossRule W Z)
    (cUV' : CrossRule U.flip W) (cUZ' : CrossRule U.flip Z)
    (φ : ProperEdgeColouring H 7) : False := by
  obtain ⟨hab,hac,hbc⟩ := three_selected_distinct U W Z huv huz hvz cUV cUZ cVZ φ
  obtain ⟨hab',hac',_⟩ := three_selected_distinct U.flip W Z huv huz hvz cUV' cUZ' cVZ φ
  have hx := three_cross_other (U.selected φ) (W.selected φ) (Z.selected φ)
    (U.other φ) (W.other φ) (Z.other φ) hab hac hbc
    (cross_other U W cUV φ hab) (cross_other U Z cUZ φ hac)
    (cross_other W Z cVZ φ hbc)
  rcases hx with h | h
  · exact hab' (by simpa using h)
  · exact hac' (by simpa using h)

/-- Two size-two colour sets with all four cross contracts have equal
missing sets. This works in each actual colour table without combining
different colourings or changing the physical legs. -/
theorem double_pairs_equal_missing {u v : V}
    (U : TerminalLegs H u) (W : TerminalLegs H v)
    (c₁₁ : CrossRule U W) (c₁₂ : CrossRule U W.flip)
    (c₂₁ : CrossRule U.flip W) (c₂₂ : CrossRule U.flip W.flip)
    (φ : ProperEdgeColouring H 7) (c : Fin 7) :
    φ.Missing u c ↔ φ.Missing v c := by
  classical
  have h11 := c₁₁ φ
  have h12 := c₁₂ φ
  have h21 := c₂₁ φ
  have h22 := c₂₂ φ
  simp only [TerminalLegs.flip_selected] at h12 h21 h22
  rw [U.missing_iff φ c, W.missing_iff φ c]
  rw [W.missing_iff, U.missing_iff] at h11 h12 h21 h22
  have hU := U.selected_ne_other φ
  have hW := W.selected_ne_other φ
  grind

/-- Root doubled at the donor: equal selections are forbidden when both
nonroot leg sets agree (the second A2 rule (*)). -/
def DoubleRootRule {u v : V} (U : TerminalLegs H u) (W : TerminalLegs H v) : Prop :=
  ∀ φ : ProperEdgeColouring H 7, U.selected φ = W.selected φ →
    ¬ (∀ c, φ.Missing u c ↔ φ.Missing v c)

/-- Three double incidences at one donor are impossible: root at one double
pair, apply both cross contracts at both other pairs and the kite rule. -/
theorem no_three_double_pairs {u v : V}
    (U : TerminalLegs H u) (W : TerminalLegs H v)
    (c₁₁ : CrossRule U W) (c₁₂ : CrossRule U W.flip)
    (c₂₁ : CrossRule U.flip W) (c₂₂ : CrossRule U.flip W.flip)
    (k₁ : DoubleRootRule U W) (k₂ : DoubleRootRule U W.flip)
    (φ : ProperEdgeColouring H 7) : False := by
  have he := double_pairs_equal_missing U W c₁₁ c₁₂ c₂₁ c₂₂ φ
  have hp : ¬ φ.Missing v (U.selected φ) := fun h =>
    U.selected_present φ ((he _).2 h)
  have hm := W.missing_iff φ (U.selected φ)
  by_cases h : U.selected φ = W.selected φ
  · exact k₁ φ h he
  · have h' : U.selected φ = W.other φ := by
      by_contra hn
      exact hp (hm.2 ⟨fun e => h e.symm, fun e => hn e.symm⟩)
    exact k₂ φ (by simpa using h') he

end Main7A2
