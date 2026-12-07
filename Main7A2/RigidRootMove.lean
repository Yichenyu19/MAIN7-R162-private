import Main7A2.TwoTerminalClosure
import Main7.FanReroot

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The sole coloured leg of a degree-two root is missing at the
uncoloured-leg parent, in every real root colouring. -/
theorem root_leg_colour_missing (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (φ : ProperEdgeColouring (FanRoot G x L.first) 7) :
    φ.Missing L.first (φ.colour (fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩)) := by
  classical
  let e : (FanRoot G x L.first).Adj x L.second :=
    fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩
  have h7 := degree_two_parent_full hc hx L.e₁.symm
  have hcount := φ.degree_add_fanMissing L.e₁ L.first
  have hcard : (φ.retainedMissing univ L.first).card = 1 := by
    rw [h7, if_pos (Or.inr rfl : L.first = x ∨ L.first = L.first)] at hcount
    omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (φ.retainedMissing univ L.first).card by omega)
  have hm : φ.Missing L.first q := (Finset.mem_filter.mp hq).2
  change φ.Missing L.first (φ.colour e)
  by_cases he : q = φ.colour e
  · exact he ▸ hm
  · have hqx : φ.Missing x q := by
      intro w ew
      have hw := fanRoot_spoke_iff.mp ew
      rcases L.exhaustive w hw.1 with h | h
      · exact False.elim (hw.2 h)
      · subst w
        exact Ne.symm he
    exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge q hqx hm⟩)

/-- Root movement is a real edge-colouring operation, not a change of
the graph's terminal identities. -/
theorem degree_two_root_move (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (φ : ProperEdgeColouring (FanRoot G x L.first) 7) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x L.second) 7, φ.FanMove ψ := by
  obtain ⟨ψ,hm,_⟩ := φ.exists_fanMove L.e₁
    (fanRoot_spoke_iff.mpr ⟨L.e₂,L.distinct.symm⟩)
    (root_leg_colour_missing hc hx L φ)
  exact ⟨ψ,hm⟩

/-- Every incident edge and missing colour of another terminal is
unchanged when the deleted root leg is moved to the other parent. -/
theorem root_move_missing_iff {x a b v : V}
    {φ : ProperEdgeColouring (FanRoot G x a) 7}
    {ψ : ProperEdgeColouring (FanRoot G x b) 7}
    (hm : φ.FanMove ψ) (hvx : v ≠ x) (hva : v ≠ a) (hvb : v ≠ b)
    (q : Fin 7) : φ.Missing v q ↔ ψ.Missing v q := by
  constructor
  · exact hm.missing_away hvx hva
  · intro h w e
    have f : (FanRoot G x b).Adj v w :=
      fanRoot_adj_of_ne (fanRoot_adj_iff.mp e).1 hvx hvb
    rw [← hm.colour_kept e f]
    exact h f

/-- The fixed A2 equivalence relation is universal over all actual
colourings at a specified deleted edge. -/
def RigidAt (G : SimpleGraph V) (x a u v : V) : Prop :=
  ∀ φ : ProperEdgeColouring (FanRoot G x a) 7,
    ∀ q, φ.Missing u q ↔ φ.Missing v q

theorem rigidAt_symm {x a u v : V} (h : RigidAt G x a u v) :
    RigidAt G x a v u := fun φ q => (h φ q).symm

theorem rigidAt_trans {x a u v w : V}
    (h : RigidAt G x a u v) (h' : RigidAt G x a v w) :
    RigidAt G x a u w := fun φ q => (h φ q).trans (h' φ q)

/-- Rigidity at either parent is equivalent, with the two different
root tables linked by an actual fan move. -/
theorem rigidAt_flip_root (hc : SevenCritical G) {x u v : V}
    (hx : G.degree x = 2) (hu : G.degree u = 2) (hv : G.degree v = 2)
    (hux : u ≠ x) (hvx : v ≠ x) (L : TerminalLegs G x)
    (hr : RigidAt G x L.first u v) : RigidAt G x L.second u v := by
  intro ψ q
  obtain ⟨φ,hm⟩ := degree_two_root_move hc hx L.flip ψ
  have hu_ne {a : V} (e : G.Adj x a) : u ≠ a := by
    have h7 := degree_two_parent_full hc hx e.symm
    intro h
    rw [← h,hu] at h7
    omega
  have hv_ne {a : V} (e : G.Adj x a) : v ≠ a := by
    have h7 := degree_two_parent_full hc hx e.symm
    intro h
    rw [← h,hv] at h7
    omega
  exact (root_move_missing_iff hm hux (hu_ne L.e₂) (hu_ne L.e₁) q).trans
    ((hr φ q).trans (root_move_missing_iff hm hvx (hv_ne L.e₂) (hv_ne L.e₁) q).symm)

end Main7A2
