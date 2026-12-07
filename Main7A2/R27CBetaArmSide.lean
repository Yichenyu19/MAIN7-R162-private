import Main7A2.R26CBetaArmOrientation

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {P Q : SimpleGraph V} {k : ℕ}

/-- Restricting a real colour table only removes edges of each colour graph. -/
theorem twoColour_restrict_le (φ : ProperEdgeColouring P k) (h : Q ≤ P)
    (a b : Fin k) : (φ.restrict h).twoColour a b ≤ φ.twoColour a b := by
  intro v w e
  obtain ⟨f,hf⟩ := e
  exact ⟨h f,hf⟩

theorem reach_mono_actual (h : Q ≤ P) {v w : V} (hr : Q.Reachable v w) :
    P.Reachable v w := by
  apply (P.reachable_iff_reflTransGen v w).2
  have hw := (Q.reachable_iff_reflTransGen v w).1 hr
  clear hr
  induction hw with
  | refl => exact .refl
  | tail _ e ih => exact .tail ih (h e)

/-- Disjoint pairs of colours preserve the entire other two-colour graph,
including every actual cut restriction. -/
theorem twoColour_disjoint_swap_restrict (φ : ProperEdgeColouring P k)
    (h : Q ≤ P) (a b c d : Fin k) (r : V)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    ((φ.kempeSwap a b r).restrict h).twoColour c d =
      (φ.restrict h).twoColour c d := by
  classical
  ext v w
  change (∃ e : Q.Adj v w, (φ.kempeSwap a b r).colour (h e) = c ∨
    (φ.kempeSwap a b r).colour (h e) = d) ↔
    ∃ e : Q.Adj v w, φ.colour (h e) = c ∨ φ.colour (h e) = d
  apply exists_congr
  intro e
  by_cases hr : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable a b (h e) hr]
    simp only [Equiv.swap_apply_eq_iff,Equiv.swap_apply_of_ne_of_ne hca hcb,
      Equiv.swap_apply_of_ne_of_ne hda hdb]
  · rw [φ.kempeSwap_colour_of_not_reachable a b (h e) hr]

variable [Fintype V] {G : SimpleGraph V} {x y u s t : V} {β : Fin k}

abbrev stemCut (G : SimpleGraph V) (x y u : V) := FanRoot (FanRoot G x y) y u

theorem stemCut_le : stemCut G x y u ≤ FanRoot G x y :=
  fun _ _ h => (fanRoot_adj_iff.mp h).1

/-- The terminal lies on the u-side of the cut first stem. -/
theorem beta_arm_terminal_side (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hut : u ≠ t)
    (e : (FanRoot G x y).Adj y u)
    (f : (FanRoot G x y).Adj u s)
    (g : (FanRoot G x y).Adj s t)
    (hf : T.col.colour f = β)
    (ha : T.col.Missing t (T.col.colour e))
    (hb : T.col.Missing t β)
    (hγβ : T.col.colour g ≠ β) :
    ((T.col.restrict (stemCut_le (G:=G) (x:=x) (y:=y) (u:=u))).twoColour
      (T.col.colour e) (T.col.colour g)).Reachable u t := by
  let H := stemCut G x y u
  let ρ := T.col.restrict (stemCut_le (G:=G) (x:=x) (y:=y) (u:=u))
  have hsub : armCut G x y u s t ≤ H :=
    fun _ _ h => (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp h).1).1
  have hl := (beta_arm_cut_orientation T hG hxy hxu hxs hxt hys hyt hut
    e f g hf ha hb hγβ).1
  have hsu : (ρ.twoColour (T.col.colour e) (T.col.colour g)).Reachable s u :=
    reach_mono_actual (twoColour_restrict_le ρ hsub _ _) hl
  have g' : H.Adj s t := fanRoot_adj_of_ne g hys.symm f.ne.symm
  exact hsu.symm.trans (show (ρ.twoColour (T.col.colour e) (T.col.colour g)).Adj s t
    from ⟨g',Or.inr rfl⟩).reachable

end Main7A2
#print axioms Main7A2.twoColour_disjoint_swap_restrict
#print axioms Main7A2.beta_arm_terminal_side
