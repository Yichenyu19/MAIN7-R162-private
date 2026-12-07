import Main7A2.R27CNormalizedKiteClosed

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {β a : Fin k}

/-- The complete root chain of a beta table avoids every other vertex
missing either of its colours. -/
theorem beta_root_chain_avoids (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (hxy : x ≠ y) (ha : a ≠ β)
    {v : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (hm : T.col.Missing v a ∨ T.col.Missing v β) :
    ¬ (T.col.twoColour a β).Reachable y v := by
  have hl := AuditBetaPath.root_link T hG ha
  have hx : T.col.Missing x a := (T.missX a).2 ha
  have hy : T.col.Missing y β := (T.missY β).2 rfl
  have hxβ : ¬ T.col.Missing x β := fun h => ((T.missX β).1 h) rfl
  have hya : ¬ T.col.Missing y a := fun h => ha ((T.missY a).1 h)
  intro hr
  have hrx := hl.trans hr
  by_cases hv : T.col.Missing v a
  · by_cases hvβ : T.col.Missing v β
    · exact hvx (NearOrbit.isolated_of_two_missing T.col hv hvβ hrx.symm).symm
    · exact T.col.three_kempe_ends_separate hxy hvx.symm hvy.symm
        (NearOrbit.endpoint_of_missing_present T.col hx hxβ)
        (NearOrbit.endpoint_of_present_missing T.col hya hy)
        (NearOrbit.endpoint_of_missing_present T.col hv hvβ) hl hrx
  · have hvβ := hm.resolve_left hv
    exact T.col.three_kempe_ends_separate hxy hvx.symm hvy.symm
      (NearOrbit.endpoint_of_missing_present T.col hx hxβ)
      (NearOrbit.endpoint_of_present_missing T.col hya hy)
      (NearOrbit.endpoint_of_present_missing T.col hv hvβ) hl hrx

/-- Swapping the complete root component changes the beta label;
the missing sets at both roots are computed exactly. -/
noncomputable def beta_root_swap (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (ha : a ≠ β) :
    AuditBetaPath.BetaTable G x y a := by
  classical
  have hl := (AuditBetaPath.root_link T hG ha).symm
  refine ⟨T.col.kempeSwap a β y,?_,?_⟩
  · intro q
    rw [T.col.missing_kempeSwap a β q y x hl,T.missX]
    simp only [ne_eq,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]
  · intro q
    rw [T.col.missing_kempeSwap a β q y y SimpleGraph.Reachable.rfl,T.missY]
    simp only [Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]

theorem beta_root_swap_missing_away (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (hxy : x ≠ y) (ha : a ≠ β)
    {v : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (hm : T.col.Missing v a ∨ T.col.Missing v β) (q : Fin k) :
    (beta_root_swap T hG ha).col.Missing v q ↔ T.col.Missing v q :=
  T.col.missing_kempeSwap_of_not_reachable a β q y v
    (beta_root_chain_avoids T hG hxy ha hvx hvy hm)

theorem beta_root_swap_edge_away (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (hxy : x ≠ y) (ha : a ≠ β)
    {v w : V} (hvx : v ≠ x) (hvy : v ≠ y)
    (hm : T.col.Missing v a ∨ T.col.Missing v β)
    (e : (FanRoot G x y).Adj v w) :
    (beta_root_swap T hG ha).col.colour e = T.col.colour e :=
  T.col.kempeSwap_colour_of_not_reachable a β e
    (beta_root_chain_avoids T hG hxy ha hvx hvy hm)

theorem beta_root_swap_edge_fixed (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G k) (ha : a ≠ β)
    {v w : V} (e : (FanRoot G x y).Adj v w)
    (h1 : T.col.colour e ≠ a) (h2 : T.col.colour e ≠ β) :
    (beta_root_swap T hG ha).col.colour e = T.col.colour e := by
  change (T.col.kempeSwap a β y).colour e = T.col.colour e
  by_cases hr : (T.col.twoColour a β).Reachable y v
  · rw [T.col.kempeSwap_colour_of_reachable a β e hr,
      Equiv.swap_apply_of_ne_of_ne h1 h2]
  · exact T.col.kempeSwap_colour_of_not_reachable a β e hr

end Main7A2
#print axioms Main7A2.beta_root_chain_avoids
#print axioms Main7A2.beta_root_swap
#print axioms Main7A2.beta_root_swap_missing_away
#print axioms Main7A2.beta_root_swap_edge_away
#print axioms Main7A2.beta_root_swap_edge_fixed
