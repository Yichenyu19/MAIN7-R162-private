import Main7A2.R42COutsidePaletteLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A cross-root outside exchange at an exterior leaf preserves
both entire root stars and both root palettes. -/
theorem r42c_cross_root_leaf_swap (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hsx : s ≠ x) (hsy : s ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {a b : Fin 7} (ha : φ.Missing x a) (hb : φ.Missing y b)
    (hs : φ.Missing s a ∨ φ.Missing s b) :
    let ψ := φ.kempeSwap a b s
    (∀ c, ψ.Missing x c ↔ φ.Missing x c) ∧
    (∀ c, ψ.Missing y c ↔ φ.Missing y c) ∧
    (∀ v (f : (FanRoot G x y).Adj x v), ψ.colour f = φ.colour f) ∧
    (∀ v (f : (FanRoot G x y).Adj y v), ψ.colour f = φ.colour f) ∧
    commonPresent ψ = commonPresent φ ∧
    (φ.Missing s a → ψ.Missing s b) ∧ (φ.Missing s b → ψ.Missing s a) := by
  classical
  dsimp only
  obtain ⟨hx,hy⟩ := five_six_exterior_outside_swap hc e φ hsx hsy ha hb hs
  refine ⟨fun c => φ.missing_kempeSwap_of_not_reachable a b c s x hx,
    fun c => φ.missing_kempeSwap_of_not_reachable a b c s y hy,
    fun v f => φ.kempeSwap_colour_of_not_reachable a b f hx,
    fun v f => φ.kempeSwap_colour_of_not_reachable a b f hy,?_,?_,?_⟩
  · exact common_palette_swap_outside hc e φ s
      (fun h => (mem_filter.mp h).2.1 ha) (fun h => (mem_filter.mp h).2.2 hb)
  · intro h
    exact (φ.missing_kempeSwap a b b s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact h)
  · intro h
    exact (φ.missing_kempeSwap a b a s s SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact h)

/-- Every outside colour missing at the six root can be installed
as the common six leaf's vacancy while keeping both root stars
and the common palette fixed. -/
theorem r42c_normalize_common_six_to_x (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ∈ commonPresent φ)
    {a : Fin 7} (ha : φ.Missing x a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ψ.Missing s a ∧ commonPresent ψ = commonPresent φ ∧
      (∀ v (g : (FanRoot G x y).Adj x v), ψ.colour g = φ.colour g) ∧
      (∀ v (g : (FanRoot G x y).Adj y v), ψ.colour g = φ.colour g) := by
  classical
  have hsx : s ≠ x := by
    intro h
    subst s
    exact (fanRoot_adj_iff.mp l).2 (Sym2.eq_swap (a := y) (b := x))
  obtain ⟨b,hb⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsb : φ.Missing s b :=
    (mem_filter.mp (show b ∈ φ.retainedMissing univ s by rw [hb]; simp)).2
  have hbout := r42c_common_six_missing_outside hc hz2 e hx hy hwC hz ezw hs φ f hf l hl hsb
  by_cases hby : φ.Missing y b
  · obtain ⟨_,_,hX,hY,hR,_,hS⟩ :=
      r42c_cross_root_leaf_swap hc e hsx l.ne.symm φ ha hby (.inr hsb)
    exact ⟨φ.kempeSwap a b s,hS hsb,hR,hX,hY⟩
  have hbx : φ.Missing x b := by
    by_contra h
    exact hbout (mem_filter.mpr ⟨mem_univ _,h,hby⟩)
  have hcount := φ.degree_add_fanMissing e y
  simp only [hy,or_true,ite_true] at hcount
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  have hmy := (mem_filter.mp hm).2
  let ρ := φ.kempeSwap b m s
  obtain ⟨hXm,hYm,hX,hY,hR,hS,_⟩ :=
    r42c_cross_root_leaf_swap hc e hsx l.ne.symm φ hbx hmy (.inl hsb)
  have hsm : ρ.Missing s m := hS hsb
  have ha' : ρ.Missing x a := (hXm a).2 ha
  have hm' : ρ.Missing y m := (hYm m).2 hmy
  obtain ⟨_,_,hX',hY',hR',_,hS'⟩ :=
    r42c_cross_root_leaf_swap hc e hsx l.ne.symm ρ ha' hm' (.inr hsm)
  refine ⟨ρ.kempeSwap a m s,hS' hsm,hR'.trans hR,?_,?_⟩
  · intro v g
    exact (hX' v g).trans (hX v g)
  · intro v g
    exact (hY' v g).trans (hY v g)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r42c_cross_root_leaf_swap
#print axioms Main7A2.AuditSpecial.r42c_normalize_common_six_to_x
