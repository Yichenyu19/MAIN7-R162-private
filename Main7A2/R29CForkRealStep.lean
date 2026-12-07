import Main7A2.R29CForkComponent

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2.ForkOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u t z : V}
namespace Frame
variable (F : Frame G x y u t z)

theorem swap_colour_mask {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (a b : C) (r i : I) {v : V} (e : (FanRoot G x y).Adj (F.vertex i) v) :
    (T.col.kempeSwap a b (F.vertex r)).colour e =
      moved a b (F.componentMask T a b r) i (T.col.colour e) := by
  classical
  by_cases h : (T.col.twoColour a b).Reachable (F.vertex r) (F.vertex i)
  · rw [T.col.kempeSwap_colour_of_reachable a b e h,
      moved,if_pos ((F.mem_componentMask T a b r i).2 h)]
  · rw [T.col.kempeSwap_colour_of_not_reachable a b e h,
      moved,if_neg (fun hm => h ((F.mem_componentMask T a b r i).1 hm))]

theorem real_step (hG : ¬ HasKColouring G 7) {S : State} (hS : F.Real S)
    (a b : C) (hab : a ≠ b) (r : I) :
    ∃ K : Finset I, S.Admissible a b r K ∧ F.Real (S.next a b K) := by
  classical
  obtain ⟨β,T,rfl⟩ := hS
  let K := F.componentMask T a b r
  refine ⟨K,F.component_admissible T hG a b hab r,?_⟩
  obtain ⟨U,hU⟩ := beta_arbitrary_swap T hG a b hab (F.vertex r)
  have hb : (if (T.col.twoColour a b).Reachable (F.vertex r) y then
      Equiv.swap a b β else β) = moved a b K 1 β := by
    unfold moved
    have hm : 1 ∈ K ↔ (T.col.twoColour a b).Reachable (F.vertex r) y :=
      F.mem_componentMask T a b r 1
    simp only [hm]
  refine ⟨_,U,?_⟩
  have ha := F.swap_colour_mask T a b r 1 F.yu
  have hd := F.swap_colour_mask T a b r 2 F.us
  have he := F.swap_colour_mask T a b r 2 F.ur
  have hp := F.swap_colour_mask T a b r 4 F.L.e₁
  have hq := F.swap_colour_mask T a b r 6 F.W.e₁
  have hh := F.swap_colour_mask T a b r 4 F.L.e₂
  have hj := F.swap_colour_mask T a b r 6 F.W.e₂
  unfold State.next Frame.state TerminalLegs.selected TerminalLegs.other
  rw [hU,hb]
  congr 1 <;> first | exact ha.symm | exact hd.symm | exact he.symm | exact hp.symm | exact hq.symm | exact hh.symm | exact hj.symm
end Frame
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.Frame.real_step
