import Main7A2.TwoVertices
import Main7A2.DonorLedger

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] {H : SimpleGraph V}

/-- Two actual physical legs at a terminal. The first is the chosen leg. -/
structure TerminalLegs (H : SimpleGraph V) (v : V) where
  first : V
  second : V
  e₁ : H.Adj v first
  e₂ : H.Adj v second
  distinct : first ≠ second
  exhaustive : ∀ w, H.Adj v w → w = first ∨ w = second

namespace TerminalLegs

variable {v : V} (L : TerminalLegs H v)
variable {k : ℕ}

def selected (φ : ProperEdgeColouring H k) : Fin k := φ.colour L.e₁
def other (φ : ProperEdgeColouring H k) : Fin k := φ.colour L.e₂

theorem missing_iff (φ : ProperEdgeColouring H k) (c : Fin k) :
    φ.Missing v c ↔ L.selected φ ≠ c ∧ L.other φ ≠ c := by
  constructor
  · intro h
    exact ⟨h L.e₁, h L.e₂⟩
  · rintro ⟨h₁,h₂⟩ w e
    rcases L.exhaustive w e with rfl | rfl
    · exact h₁
    · exact h₂

theorem selected_present (φ : ProperEdgeColouring H k) :
    ¬ φ.Missing v (L.selected φ) := fun h => h L.e₁ rfl

theorem selected_ne_other (φ : ProperEdgeColouring H k) :
    L.selected φ ≠ L.other φ := φ.proper L.e₁ L.e₂ L.distinct

end TerminalLegs

variable {u v z : V}

/-- This is exactly the first cross-occurrence rule (*) of A2, rewritten
as a prohibition on two selected colours both missing at the opposite terminal.
It is quantified over the SAME rooted deleted-edge graph. -/
def CrossRule (U : TerminalLegs H u) (W : TerminalLegs H v) : Prop :=
  ∀ φ : ProperEdgeColouring H 7,
    φ.Missing v (U.selected φ) → φ.Missing u (W.selected φ) → False

theorem crossRule_symm {U : TerminalLegs H u} {W : TerminalLegs H v}
    (h : CrossRule U W) : CrossRule W U := fun φ a b => h φ b a

private theorem endpoint (φ : ProperEdgeColouring H 7)
    {w : V} {a b : Fin 7} (ha : ¬ φ.Missing w a) (hb : φ.Missing w b) :
    ∃! y, (φ.twoColour a b).Adj w y := by
  obtain ⟨y,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨y, ⟨e,Or.inl he⟩, ?_⟩
  rintro y' ⟨e',h' | h'⟩
  · by_contra hn
    exact φ.proper e' e hn (h'.trans he.symm)
  · exact False.elim (hb e' h')

private theorem missing_swap_fixed (φ : ProperEdgeColouring H 7)
    {a b c : Fin 7} {root w : V} (hca : c ≠ a) (hcb : c ≠ b)
    (hm : φ.Missing w c) : (φ.kempeSwap a b root).Missing w c := by
  by_cases h : (φ.twoColour a b).Reachable root w
  · apply (φ.missing_kempeSwap a b c root w h).2
    simpa only [Equiv.swap_apply_of_ne_of_ne hca hcb] using hm
  · exact (φ.missing_kempeSwap_of_not_reachable a b c root w h).2 hm

private theorem selected_swap_fixed (L : TerminalLegs H z)
    (φ : ProperEdgeColouring H 7) {a b : Fin 7} {root : V}
    (ha : L.selected φ ≠ a) (hb : L.selected φ ≠ b) :
    L.selected (φ.kempeSwap a b root) = L.selected φ := by
  unfold TerminalLegs.selected at *
  by_cases h : (φ.twoColour a b).Reachable root z
  · rw [φ.kempeSwap_colour_of_reachable a b L.e₁ h,
      Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable a b L.e₁ h

private theorem fresh_three (φ : ProperEdgeColouring H 7)
    (U : TerminalLegs H u) (W : TerminalLegs H v) (Z : TerminalLegs H z) :
    ∃ c : Fin 7, φ.Missing u c ∧ φ.Missing v c ∧ φ.Missing z c := by
  classical
  let A : Finset (Fin 7) := {U.selected φ, U.other φ}
  let B : Finset (Fin 7) := {W.selected φ, W.other φ}
  let C : Finset (Fin 7) := {Z.selected φ, Z.other φ}
  have ha : A.card = 2 := by simp [A, U.selected_ne_other φ]
  have hb : B.card = 2 := by simp [B, W.selected_ne_other φ]
  have hc : C.card = 2 := by simp [C, Z.selected_ne_other φ]
  have hcard : ((A ∪ B) ∪ C).card < (univ : Finset (Fin 7)).card := by
    have h₁ := Finset.card_union_le A B
    have h₂ := Finset.card_union_le (A ∪ B) C
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨c,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hA : c ∉ A := fun h => hn (Finset.mem_union_left C (Finset.mem_union_left B h))
  have hB : c ∉ B := fun h => hn (Finset.mem_union_left C (Finset.mem_union_right A h))
  have hC : c ∉ C := fun h => hn (Finset.mem_union_right (A ∪ B) h)
  refine ⟨c, (U.missing_iff φ c).2 ?_, (W.missing_iff φ c).2 ?_,
    (Z.missing_iff φ c).2 ?_⟩
  · simpa [A, ne_comm] using hA
  · simpa [B, ne_comm] using hB
  · simpa [C, ne_comm] using hC

/-- Equal selected colours force a complete Kempe connection for every
jointly missing colour, provided the universal cross rule holds. -/
theorem equal_selected_link (U : TerminalLegs H u) (W : TerminalLegs H v)
    (cross : CrossRule U W) (φ : ProperEdgeColouring H 7)
    (a b : Fin 7) (hu : U.selected φ = a) (hv : W.selected φ = a)
    (mu : φ.Missing u b) (mv : φ.Missing v b) :
    (φ.twoColour a b).Reachable u v := by
  by_contra h
  let ψ := φ.kempeSwap a b u
  have hU : U.selected ψ = b := by
    unfold TerminalLegs.selected at hu ⊢
    rw [φ.kempeSwap_colour_of_reachable a b U.e₁ SimpleGraph.Reachable.rfl,
      hu, Equiv.swap_apply_left]
  have hW : W.selected ψ = a := by
    unfold TerminalLegs.selected at hv ⊢
    rw [φ.kempeSwap_colour_of_not_reachable a b W.e₁ h, hv]
  apply cross ψ
  · rw [hU]
    exact (φ.missing_kempeSwap_of_not_reachable a b b u v h).2 mv
  · rw [hW]
    exact (φ.missing_kempeSwap a b a u u SimpleGraph.Reachable.rfl).2
      (by simpa only [Equiv.swap_apply_left] using mu)

/-- A2 three-selection lemma, pair version. This is a genuine graph-colouring
proof conditional only on the three universally quantified cross rules.
No abstract exchange operation or finite search is used. -/
theorem three_selected_pair_ne (U : TerminalLegs H u) (W : TerminalLegs H v)
    (Z : TerminalLegs H z) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (cUV : CrossRule U W) (cUZ : CrossRule U Z) (cVZ : CrossRule W Z)
    (φ : ProperEdgeColouring H 7) : U.selected φ ≠ W.selected φ := by
  intro heq
  let a := U.selected φ
  let b := Z.selected φ
  have hu : U.selected φ = a := rfl
  have hv : W.selected φ = a := heq.symm
  have hz : Z.selected φ = b := rfl
  obtain ⟨c,mu,mv,mz⟩ := fresh_three φ U W Z
  have pa : ¬ φ.Missing u a := U.selected_present φ
  have pv : ¬ φ.Missing v a := by rw [← hv]; exact W.selected_present φ
  have pb : ¬ φ.Missing z b := Z.selected_present φ
  have link := equal_selected_link U W cUV φ a c hu hv mu mv
  have eu := endpoint φ pa mu
  have ev := endpoint φ pv mv
  by_cases hab : a = b
  · have hz' : Z.selected φ = a := hz.trans hab.symm
    have pz : ¬ φ.Missing z a := by rw [← hz']; exact Z.selected_present φ
    have lz := equal_selected_link U Z cUZ φ a c hu hz' mu mz
    exact (φ.three_kempe_ends_separate huv huz hvz eu ev (endpoint φ pz mz) link) lz
  -- Remove a from the third terminal, while keeping both selected a legs.
  have normalize : ∃ χ : ProperEdgeColouring H 7,
      U.selected χ = a ∧ W.selected χ = a ∧ Z.selected χ = b ∧ χ.Missing z a := by
    by_cases ma : φ.Missing z a
    · exact ⟨φ,hu,hv,hz,ma⟩
    · have sep := φ.three_kempe_ends_separate huv huz hvz eu ev (endpoint φ ma mz) link
      have zu : ¬ (φ.twoColour a c).Reachable z u := fun h => sep h.symm
      have zv : ¬ (φ.twoColour a c).Reachable z v := fun h => sep (link.trans h.symm)
      let χ := φ.kempeSwap a c z
      have h1 : U.selected χ = a := (φ.kempeSwap_colour_of_not_reachable a c U.e₁ zu).trans hu
      have h2 : W.selected χ = a := (φ.kempeSwap_colour_of_not_reachable a c W.e₁ zv).trans hv
      have hbc : b ≠ c := fun h => pb (h.symm ▸ mz)
      have h3 : Z.selected χ = b :=
        (selected_swap_fixed Z φ (by simpa only [hz] using Ne.symm hab)
          (by simpa only [hz] using hbc)).trans hz
      have h4 : χ.Missing z a :=
        (φ.missing_kempeSwap a c a z z SimpleGraph.Reachable.rfl).2
          (by simpa only [Equiv.swap_apply_left] using mz)
      exact ⟨χ,h1,h2,h3,h4⟩
  obtain ⟨χ,hU,hW,hZ,mA⟩ := normalize
  have pU : ¬ χ.Missing u b := by
    intro h
    apply cUZ χ
    · simpa only [hU] using mA
    · simpa only [hZ] using h
  have pW : ¬ χ.Missing v b := by
    intro h
    apply cVZ χ
    · simpa only [hW] using mA
    · simpa only [hZ] using h
  have pZ : ¬ χ.Missing z b := by rw [← hZ]; exact Z.selected_present χ
  obtain ⟨d,du,dv,dz⟩ := fresh_three χ U W Z
  have eU := endpoint χ pU du
  have eW := endpoint χ pW dv
  have eZ := endpoint χ pZ dz
  have sep : ¬ (χ.twoColour b d).Reachable z u ∨ ¬ (χ.twoColour b d).Reachable z v := by
    by_cases h : (χ.twoColour b d).Reachable z u
    · exact Or.inr (χ.three_kempe_ends_separate huz.symm hvz.symm huv eZ eU eW h)
    · exact Or.inl h
  let ψ := χ.kempeSwap b d z
  have hZ' : Z.selected ψ = d := by
    unfold TerminalLegs.selected at hZ ⊢
    rw [χ.kempeSwap_colour_of_reachable b d Z.e₁ SimpleGraph.Reachable.rfl,
      hZ, Equiv.swap_apply_left]
  have had : a ≠ d := by
    intro e
    have hp : ¬ χ.Missing u a := by rw [← hU]; exact U.selected_present χ
    exact hp (e.symm ▸ du)
  have mA' : ψ.Missing z a := missing_swap_fixed χ hab had mA
  rcases sep with h | h
  · have hU' : U.selected ψ = a := (χ.kempeSwap_colour_of_not_reachable b d U.e₁ h).trans hU
    exact cUZ ψ (by simpa only [hU'] using mA')
      (by rw [hZ']; exact (χ.missing_kempeSwap_of_not_reachable b d d z u h).2 du)
  · have hW' : W.selected ψ = a := (χ.kempeSwap_colour_of_not_reachable b d W.e₁ h).trans hW
    exact cVZ ψ (by simpa only [hW'] using mA')
      (by rw [hZ']; exact (χ.missing_kempeSwap_of_not_reachable b d d z v h).2 dv)

/-- All three selected colours are pairwise distinct in the same actual
colouring, by relabelling the three physical terminals. -/
theorem three_selected_distinct (U : TerminalLegs H u) (W : TerminalLegs H v)
    (Z : TerminalLegs H z) (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (cUV : CrossRule U W) (cUZ : CrossRule U Z) (cVZ : CrossRule W Z)
    (φ : ProperEdgeColouring H 7) :
    U.selected φ ≠ W.selected φ ∧ U.selected φ ≠ Z.selected φ ∧
      W.selected φ ≠ Z.selected φ :=
  ⟨three_selected_pair_ne U W Z huv huz hvz cUV cUZ cVZ φ,
    three_selected_pair_ne U Z W huz huv hvz.symm cUZ cUV (crossRule_symm cVZ) φ,
    three_selected_pair_ne W Z U hvz huv.symm huz.symm cVZ
      (crossRule_symm cUV) (crossRule_symm cUZ) φ⟩

end Main7A2
