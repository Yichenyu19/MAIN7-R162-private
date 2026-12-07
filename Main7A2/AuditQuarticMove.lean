import Main7A2.AuditFourSixTwoSixPayment
import Main7A2.AuditFourSixPairLock
import Main7A2.AuditFourSevenDoubleProjection
import Main7A2.AuditFourExactCapacity
import Main7A2.R26CCutVacancies
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G P : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] in
/-- A single actual edge is recoloured, preserving every other
physical edge and all vacancies except the new colour at its ends. -/
theorem recolour_edge_exact (φ : ProperEdgeColouring P 7)
    {v w : V} (e : P.Adj v w) {a : Fin 7}
    (hv : φ.Missing v a) (hw : φ.Missing w a) :
    ∃ ψ : ProperEdgeColouring P 7,
      ψ.colour e = a ∧
      (∀ {r s : V} (f : P.Adj r s), s(r,s) ≠ s(v,w) → ψ.colour f = φ.colour f) ∧
      (∀ {r : V} {p : Fin 7}, (p ≠ a ∨ (r ≠ v ∧ r ≠ w)) →
        φ.Missing r p → ψ.Missing r p) ∧
      ψ.Missing v (φ.colour e) ∧ ψ.Missing w (φ.colour e) := by
  classical
  let Q := FanRoot P v w
  have hQP : Q ≤ P := fun _ _ h => (fanRoot_adj_iff.mp h).1
  let ρ := φ.restrict hQP
  have hv' : ρ.Missing v a := fun _ h => hv (hQP h)
  have hw' : ρ.Missing w a := fun _ h => hw (hQP h)
  let ψ := ρ.restoreEdge a hv' hw'
  refine ⟨ψ,ρ.restoreEdge_colour_on_root a hv' hw' e,?_,?_,?_,?_⟩
  · intro r s f hn
    exact ρ.restoreEdge_colour_on_retained a hv' hw' (fanRoot_adj_iff.mpr ⟨f,hn⟩)
  · intro r p h hp
    rcases h with h | ⟨hrv,hrw⟩
    · exact restoreEdge_missing_other ρ a p hv' hw' (fun _ f => hp (hQP f)) h.symm
    · exact restoreEdge_missing_away ρ a p hv' hw' hrv hrw (fun _ f => hp (hQP f))
  · exact restoreEdge_missing_other ρ a (φ.colour e) hv' hw'
      (missing_of_restrict_cut φ hQP e (fun h => (fanRoot_adj_iff.mp h).2 rfl))
      (fun h => hv e h.symm)
  · have h : ρ.Missing w (φ.colour e) := by
      have h' := missing_of_restrict_cut φ hQP e.symm
        (fun h => (fanRoot_adj_iff.mp h.symm).2 rfl)
      exact fun _ f hf => h' f (hf.trans (φ.symmetric e.symm).symm)
    exact restoreEdge_missing_other ρ a (φ.colour e) hv' hw' h (fun h => hv e h.symm)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Fan move with roots ordered as leaf, centre, rather than
centre, leaf. All stated vacancies and colours refer to this move. -/
theorem quartic_move_root (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (e : G.Adj x y) (f : (FanRoot G x y).Adj y w)
    (hm : φ.Missing x (φ.colour f)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7,
      (∀ {u v : V} (g : (FanRoot G x y).Adj u v)
        (g' : (FanRoot G w y).Adj u v), ψ.colour g' = φ.colour g) ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} {p : Fin 7}, v ≠ y → v ≠ x → φ.Missing v p → ψ.Missing v p) ∧
      (∀ {p : Fin 7}, p ≠ φ.colour f → φ.Missing x p → ψ.Missing x p) ∧
      (∀ g : (FanRoot G w y).Adj y x, ψ.colour g = φ.colour f) ∧
      ψ.Missing w (φ.colour f) := by
  classical
  have hrev : FanRoot G x y = FanRoot G y x := by
    simp only [FanRoot,Sym2.eq_swap (a := x) (b := y)]
  let ρ : ProperEdgeColouring (FanRoot G y x) 7 := φ.restrict (le_of_eq hrev.symm)
  have f' : (FanRoot G y x).Adj y w := hrev ▸ f
  have hcol : ρ.colour f' = φ.colour f := rfl
  have hm' : ρ.Missing x (ρ.colour f') := fun _ ed he =>
    hm ((le_of_eq hrev.symm) ed) (he.trans hcol)
  obtain ⟨σ,hmove,hfill⟩ := ρ.exists_fanMove e.symm f' hm'
  have hrev' : FanRoot G y w = FanRoot G w y := by
    simp only [FanRoot,Sym2.eq_swap (a := y) (b := w)]
  let ψ : ProperEdgeColouring (FanRoot G w y) 7 := σ.restrict (le_of_eq hrev'.symm)
  have keep {u v : V} (g : (FanRoot G x y).Adj u v) (g' : (FanRoot G w y).Adj u v) :
      ψ.colour g' = φ.colour g := hmove.colour_kept (hrev ▸ g) (hrev'.symm ▸ g')
  have fill (g : (FanRoot G w y).Adj y x) : ψ.colour g = φ.colour f :=
    (hfill (hrev'.symm ▸ g)).trans hcol
  have hy (p : Fin 7) : ψ.Missing y p ↔ φ.Missing y p := by
    constructor
    · intro h
      have h' : σ.Missing y p := fun _ ed he => h (hrev' ▸ ed) he
      exact fun _ ed he => ((hmove.missing_centre p).1 h') (hrev ▸ ed) he
    · intro h
      have h' : ρ.Missing y p := fun _ ed he => h ((le_of_eq hrev.symm) ed) he
      exact fun _ ed he => ((hmove.missing_centre p).2 h') ((le_of_eq hrev'.symm) ed) he
  refine ⟨ψ,keep,hy,?_,?_,fill,?_⟩
  · intro v p hvy hvx h
    have h' : ρ.Missing v p := fun _ ed he => h ((le_of_eq hrev.symm) ed) he
    exact fun _ ed he => (hmove.missing_away hvy hvx h') ((le_of_eq hrev'.symm) ed) he
  · intro p hp h v ed he
    by_cases hv : v = y
    · subst v
      exact hp (he.symm.trans ((ψ.symmetric ed).trans (fill ed.symm)))
    · have ed' : (FanRoot G x y).Adj x v :=
        (fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp ed).1,hv⟩)
      exact h ed' ((keep ed' ed).symm.trans he)
  · have h := AuditMigration.new_leaf_missing hmove f'
    exact fun _ ed he => h ((le_of_eq hrev'.symm) ed) (he.trans hcol.symm)

/-- A root-avoiding exchange makes a prescribed outside vacancy
at an exterior point and keeps the entire centre star. -/
theorem quartic_exterior_swap (hc : SevenCritical G)
    {x y z : V} (e : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {m p : Fin 7}
    (hm : φ.Missing x m) (hp : φ.Missing y p)
    (hz : φ.Missing z m ∨ φ.Missing z p) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      (∀ a, ψ.Missing x a ↔ φ.Missing x a) ∧
      (∀ a, ψ.Missing y a ↔ φ.Missing y a) ∧
      (∀ {v : V} (f : (FanRoot G x y).Adj y v), ψ.colour f = φ.colour f) ∧
      (∀ {v w : V} (f : (FanRoot G x y).Adj v w),
        φ.colour f ≠ m → φ.colour f ≠ p → ψ.colour f = φ.colour f) ∧
      (∀ {v : V} {a : Fin 7}, a ≠ m → a ≠ p → φ.Missing v a → ψ.Missing v a) ∧
      (ψ.Missing z m ↔ φ.Missing z p) ∧
      (ψ.Missing z p ↔ φ.Missing z m) := by
  classical
  obtain ⟨hx,hy⟩ := five_six_exterior_outside_swap hc e φ hzx hzy hm hp hz
  let ψ := φ.kempeSwap m p z
  refine ⟨ψ,fun a => φ.missing_kempeSwap_of_not_reachable m p a z x hx,
    fun a => φ.missing_kempeSwap_of_not_reachable m p a z y hy,
    fun f => φ.kempeSwap_colour_of_not_reachable m p f hy,?_,?_,?_,?_⟩
  · intro v w f ha hb
    by_cases hr : (φ.twoColour m p).Reachable z v
    · rw [φ.kempeSwap_colour_of_reachable m p f hr,Equiv.swap_apply_of_ne_of_ne ha hb]
    · exact φ.kempeSwap_colour_of_not_reachable m p f hr
  · intro v a ha hb h
    exact missing_swap_fixed_colour φ m p a z v ha hb h
  · rw [φ.missing_kempeSwap m p m z z SimpleGraph.Reachable.rfl,Equiv.swap_apply_left]
  · rw [φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl,Equiv.swap_apply_right]

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.recolour_edge_exact
#print axioms Main7A2.AuditSpecial.quartic_move_root
#print axioms Main7A2.AuditSpecial.quartic_exterior_swap
