import Main7A2.RigidRootMove

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}

namespace TerminalLegs

/-- At a physical two-leg terminal the two used colours are exactly
the colours on its original two incident edges. -/
theorem used_colours_eq {u : V} (L : TerminalLegs H u)
    (φ : ProperEdgeColouring H 7) :
    φ.usedColours u = {L.selected φ, L.other φ} := by
  classical
  ext c
  rw [φ.mem_usedColours, L.missing_iff, Finset.mem_insert, Finset.mem_singleton]
  grind

theorem used_colours_card {u : V} (L : TerminalLegs H u)
    (φ : ProperEdgeColouring H 7) :
    (φ.usedColours u).card = 2 := by
  classical
  rw [L.used_colours_eq]
  simp [L.selected_ne_other φ]

theorem exists_missing_colour {u : V} (L : TerminalLegs H u)
    (φ : ProperEdgeColouring H 7) : ∃ q, φ.Missing u q := by
  classical
  obtain ⟨q,_,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (φ.usedColours u).card < (univ : Finset (Fin 7)).card by
      simp [L.used_colours_card])
  exact ⟨q,by simpa only [φ.mem_usedColours,not_not] using hq⟩

end TerminalLegs

/-- A universal equal-leg-set class cannot contain three distinct
two-degree terminals. Same rooted graph, all complete Kempe swaps. -/
theorem rigid_legs_no_three {u v z : V}
    (L : TerminalLegs H u) (φ : ProperEdgeColouring H 7)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (huv' : ∀ ψ : ProperEdgeColouring H 7, ∀ q, ψ.Missing u q ↔ ψ.Missing v q)
    (huz' : ∀ ψ : ProperEdgeColouring H 7, ∀ q, ψ.Missing u q ↔ ψ.Missing z q) :
    False := by
  obtain ⟨q,hq⟩ := L.exists_missing_colour φ
  exact rigid_triple_impossible (Family := fun _ => True)
    (fun _ _ _ _ => True.intro) φ True.intro huv huz hvz
    (fun ψ _ => huv' ψ) (fun ψ _ => huz' ψ) (L.selected_present φ) hq

/-- A donor cannot select one member of a rigid pair and a different
nonroot terminal. The contradiction uses one real reachable colouring
with disjoint used-colour sets. -/
theorem rigid_legs_cross_impossible {u v z : V}
    (U : TerminalLegs H u) (Z : TerminalLegs H z)
    (φ : ProperEdgeColouring H 7)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (huv' : ∀ ψ : ProperEdgeColouring H 7, ∀ q, ψ.Missing u q ↔ ψ.Missing v q)
    (cross : CrossRule U Z) : False := by
  obtain ⟨ψ,_,_,hdis⟩ := rigid_pair_separate_third (Family := fun _ => True)
    (fun _ _ _ _ => True.intro) φ True.intro huv huz hvz (fun ψ _ => huv' ψ)
    (by rw [U.used_colours_card φ,Z.used_colours_card φ]; decide)
  have hu : U.selected ψ ∈ ψ.usedColours u :=
    (ψ.mem_usedColours u _).2 (U.selected_present ψ)
  have hz : Z.selected ψ ∈ ψ.usedColours z :=
    (ψ.mem_usedColours z _).2 (Z.selected_present ψ)
  have hmz : ψ.Missing z (U.selected ψ) := by
    by_contra hn
    exact (Finset.disjoint_left.mp hdis) hu ((ψ.mem_usedColours z _).2 hn)
  have hmu : ψ.Missing u (Z.selected ψ) := by
    by_contra hn
    exact (Finset.disjoint_left.mp hdis) ((ψ.mem_usedColours u _).2 hn) hz
  exact cross ψ hmz hmu

/-- The equal-leg-set condition makes the second rooted rule impossible
when either of the two nonroot terminals has both legs available. -/
theorem rigid_legs_kite_impossible {u v : V}
    (U : TerminalLegs H u) (W : TerminalLegs H v)
    (φ : ProperEdgeColouring H 7)
    (he : ∀ q, φ.Missing u q ↔ φ.Missing v q)
    (k₁ : DoubleRootRule U W) (k₂ : DoubleRootRule U W.flip) : False := by
  have hp : ¬ φ.Missing v (U.selected φ) :=
    fun h => U.selected_present φ ((he _).2 h)
  by_cases h : U.selected φ = W.selected φ
  · exact k₁ φ h he
  · have h' : U.selected φ = W.other φ := by
      by_contra hn
      exact hp ((W.missing_iff φ _).2 ⟨fun e => h e.symm, fun e => hn e.symm⟩)
    exact k₂ φ (by simpa only [TerminalLegs.flip_selected] using h') he

end Main7A2
