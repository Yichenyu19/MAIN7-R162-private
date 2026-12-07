import Main7A2.PhysicalDonorLedger
import Main7A2.TerminalRestoration

open Main7 Finset

namespace Main7A2

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

abbrev triangleCore (G : SimpleGraph V) (x a b : V) : SimpleGraph V :=
  FanRoot (FanRoot (FanRoot G x a) x b) a b

theorem restoreEdge_missing_other {a b v : V}
    (φ : ProperEdgeColouring (FanRoot G a b) k) (c q : Fin k)
    (ha : φ.Missing a c) (hb : φ.Missing b c)
    (hq : φ.Missing v q) (hcq : c ≠ q) :
    (φ.restoreEdge c ha hb).Missing v q := by
  classical
  intro w e
  by_cases h : s(v,w) = s(a,b)
  · simpa only [ProperEdgeColouring.restoreEdge,dite_eq_left h] using hcq
  · let er : (FanRoot G a b).Adj v w := fanRoot_adj_iff.mpr ⟨e,h⟩
    intro he
    apply hq er
    exact (φ.restoreEdge_colour_on_retained c ha hb er).symm.trans he

/-- Restore the actual three removed edges, with pairwise distinct colours. -/
theorem restore_triangle {x a b : V}
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (isolated : ∀ c : Fin k, φ.Missing x c)
    {p q r : Fin k} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : φ.Missing a p) (hb : φ.Missing b q)
    (har : φ.Missing a r) (hbr : φ.Missing b r) : HasKColouring G k := by
  let ψ := φ.restoreEdge r har hbr
  have hxb : ψ.Missing x q := restoreEdge_missing_other φ r q har hbr
    (isolated q) hqr.symm
  have hbq : ψ.Missing b q := restoreEdge_missing_other φ r q har hbr hb hqr.symm
  let χ := ψ.restoreEdge q hxb hbq
  have hxp : χ.Missing x p := restoreEdge_missing_other ψ q p hxb hbq
    (restoreEdge_missing_other φ r p har hbr (isolated p) hpr.symm) hpq.symm
  have hap : χ.Missing a p := restoreEdge_missing_other ψ q p hxb hbq
    (restoreEdge_missing_other φ r p har hbr ha hpr.symm) hpq.symm
  exact ⟨χ.restoreEdge p hxp hap⟩

theorem triangle_terminal_missing {x a b : V} (L : TerminalLegs G x)
    (ha : L.first = a) (hb : L.second = b)
    (φ : ProperEdgeColouring (triangleCore G x a b) k) (c : Fin k) :
    φ.Missing x c := by
  intro w e
  have e' := (fanRoot_adj_iff.mp e).1
  have hxb := (fanRoot_spoke_iff.mp e').2
  have hxa := (fanRoot_spoke_iff.mp (fanRoot_adj_iff.mp e').1).2
  rcases L.exhaustive w (fanRoot_spoke_iff.mp (fanRoot_adj_iff.mp e').1).1 with h | h
  · exact False.elim (hxa (h.trans ha))
  · exact False.elim (hxb (h.trans hb))

def MissingPair {H : SimpleGraph V} (φ : ProperEdgeColouring H k)
    (v : V) (p q : Fin k) : Prop :=
  ∀ c, φ.Missing v c ↔ c = p ∨ c = q

/-- Two common missing colours force exactly those colours at each parent. -/
theorem triangle_common_pair_exact {x a b : V}
    (hG : ¬ HasKColouring G k)
    (φ : ProperEdgeColouring (triangleCore G x a b) k)
    (isolated : ∀ c : Fin k, φ.Missing x c)
    {p q : Fin k} (hne : p ≠ q)
    (hap : φ.Missing a p) (haq : φ.Missing a q)
    (hbp : φ.Missing b p) (hbq : φ.Missing b q) :
    MissingPair φ a p q ∧ MissingPair φ b p q := by
  constructor
  · intro c
    constructor
    · intro hc
      by_contra hn
      have hcp : c ≠ p := fun h => hn (Or.inl h)
      have hcq : c ≠ q := fun h => hn (Or.inr h)
      exact hG (restore_triangle φ isolated hcq hcp hne.symm hc hbq hap hbp)
    · rintro (rfl | rfl)
      · exact hap
      · exact haq
  · intro c
    constructor
    · intro hc
      by_contra hn
      have hcp : c ≠ p := fun h => hn (Or.inl h)
      have hcq : c ≠ q := fun h => hn (Or.inr h)
      exact hG (restore_triangle φ isolated hcq.symm hne.symm hcp haq hc hap hbp)
    · rintro (rfl | rfl)
      · exact hbp
      · exact hbq

theorem missingPair_swap_on {H : SimpleGraph V} (φ : ProperEdgeColouring H k)
    {v root : V} {p q s t : Fin k} (h : MissingPair φ v p q)
    (hr : (φ.twoColour s t).Reachable root v) :
    MissingPair (φ.kempeSwap s t root) v (Equiv.swap s t p) (Equiv.swap s t q) := by
  intro c
  rw [φ.missing_kempeSwap s t c root v hr,h]
  simp only [Equiv.swap_apply_eq_iff]

theorem missingPair_swap_off {H : SimpleGraph V} (φ : ProperEdgeColouring H k)
    {v root : V} {p q s t : Fin k} (h : MissingPair φ v p q)
    (hr : ¬ (φ.twoColour s t).Reachable root v) :
    MissingPair (φ.kempeSwap s t root) v p q := by
  intro c
  rw [φ.missing_kempeSwap_of_not_reachable s t c root v hr,h]

end Main7A2
