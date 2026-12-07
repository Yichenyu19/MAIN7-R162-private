import Main7A2.RigidLegSeparation

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Move to any actual parent of the same degree-two terminal. -/
theorem degree_two_root_move_any (hc : SevenCritical G) {x a b : V}
    (hx : G.degree x = 2) (ha : G.Adj x a) (hb : G.Adj x b)
    (φ : ProperEdgeColouring (FanRoot G x a) 7) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x b) 7, φ.FanMove ψ := by
  classical
  by_cases he : a = b
  · subst b
    exact ⟨φ,⟨fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ _ h => h⟩⟩
  let L := legsOfTwo G hx ha
  have hfirst : L.first = a := rfl
  have hsecond : L.second = b := by
    rcases L.exhaustive b hb with h | h
    · exact False.elim (he (h.trans hfirst).symm)
    · exact h.symm
  have exhaust (w : V) (e : G.Adj x w) : w = a ∨ w = b := by
    simpa only [hfirst,hsecond] using L.exhaustive w e
  let C : TerminalLegs G x := ⟨a,b,ha,hb,he,exhaust⟩
  exact degree_two_root_move hc hx C φ

/-- The universal leg-set relation is independent of which actual
parent is selected for the root edge. -/
theorem rigidAt_any_root_parent (hc : SevenCritical G) {x a b u v : V}
    (hx : G.degree x = 2) (hu : G.degree u = 2) (hv : G.degree v = 2)
    (hux : u ≠ x) (hvx : v ≠ x)
    (ha : G.Adj x a) (hb : G.Adj x b)
    (hr : RigidAt G x a u v) : RigidAt G x b u v := by
  intro ψ q
  obtain ⟨φ,hm⟩ := degree_two_root_move_any hc hx hb ha ψ
  have hu_ne {y : V} (e : G.Adj x y) : u ≠ y := by
    have h7 := degree_two_parent_full hc hx e.symm
    intro h
    rw [← h,hu] at h7
    omega
  have hv_ne {y : V} (e : G.Adj x y) : v ≠ y := by
    have h7 := degree_two_parent_full hc hx e.symm
    intro h
    rw [← h,hv] at h7
    omega
  exact (root_move_missing_iff hm hux (hu_ne hb) (hu_ne ha) q).trans
    ((hr φ q).trans (root_move_missing_iff hm hvx (hv_ne hb) (hv_ne ha) q).symm)

namespace DonorPairs

variable {I : Type*} [Fintype I] {d : V} (A : DonorPairs G d I)

/-- A donor double at two distinct nonroot terminals forces universal
equality of their two leg sets in the real rooted graph. -/
theorem double_forces_rigid (hc : SevenCritical G) (cross : A.RootCross)
    {r i j : I} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    (hi : A.Double i) (hj : A.Double j) :
    RigidAt G (A.terminal r) (A.legs r).first (A.terminal i) (A.terminal j) := by
  intro φ q
  let U := A.rootLegs hc r i hir
  let W := A.rootLegs hc r j hjr
  exact double_pairs_equal_missing U W
    (cross r i j hir hjr hij U W (A.sees_first i) (A.sees_first j))
    (cross r i j hir hjr hij U W.flip (A.sees_first i) hj)
    (cross r i j hir hjr hij U.flip W hi (A.sees_first j))
    (cross r i j hir hjr hij U.flip W.flip hi hj) φ q

/-- The rigid partner need not itself be met by the donor. The two
actual selected terminals cannot be one member and an outsider. -/
theorem rigid_cross_forbidden (hc : SevenCritical G) (cross : A.RootCross)
    {r i j : I} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    {v : V} (hiv : A.terminal i ≠ v) (hvj : v ≠ A.terminal j)
    (he : RigidAt G (A.terminal r) (A.legs r).first (A.terminal i) v) : False := by
  let U := A.rootLegs hc r i hir
  let W := A.rootLegs hc r j hjr
  obtain ⟨φ⟩ := A.root_colourable hc r
  exact rigid_legs_cross_impossible U W φ hiv (fun h => hij (A.injective h)) hvj he
    (cross r i j hir hjr hij U W (A.sees_first i) (A.sees_first j))

/-- If the donor is double at the root and at one nonroot terminal,
it cannot meet a rigid pair of nonroot terminals. -/
theorem rigid_kite_forbidden (hc : SevenCritical G) (kite : A.RootKite)
    {r i j : I} (hir : i ≠ r) (hjr : j ≠ r) (hij : i ≠ j)
    (hr : A.Double r) (hj : A.Double j)
    (he : RigidAt G (A.terminal r) (A.legs r).first (A.terminal i) (A.terminal j)) :
    False := by
  let U := A.rootLegs hc r i hir
  let W := A.rootLegs hc r j hjr
  obtain ⟨φ⟩ := A.root_colourable hc r
  exact rigid_legs_kite_impossible U W φ (he φ)
    (kite r i j hr hir hjr hij U W (A.sees_first i) (A.sees_first j))
    (kite r i j hr hir hjr hij U W.flip (A.sees_first i) hj)

end DonorPairs

end Main7A2
