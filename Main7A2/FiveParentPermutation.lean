import Main7A2.ProtectedTripleBalance
import Main7A2.FiveTerminalTwins

open Main7 Finset
namespace Main7A2
variable {V : Type*} [DecidableEq V] {H : SimpleGraph V} {k : ℕ}

noncomputable def twinSwapColouring (φ : ProperEdgeColouring H k) {a b : V}
    (ht : ∀ v, H.Adj a v ↔ H.Adj b v) : ProperEdgeColouring H k :=
  transportColouring φ (Equiv.swap a b) (twin_swap_preserves_adj ht)

theorem twinSwap_missing_left (φ : ProperEdgeColouring H k) {a b : V}
    (ht : ∀ v, H.Adj a v ↔ H.Adj b v) (r : Fin k) :
    (twinSwapColouring φ ht).Missing a r ↔ φ.Missing b r := by
  exact (transportColouring_missing φ (Equiv.swap a b) (twin_swap_preserves_adj ht) a r).trans
    (by rw [Equiv.swap_apply_left])

theorem twinSwap_missing_right (φ : ProperEdgeColouring H k) {a b : V}
    (ht : ∀ v, H.Adj a v ↔ H.Adj b v) (r : Fin k) :
    (twinSwapColouring φ ht).Missing b r ↔ φ.Missing a r := by
  exact (transportColouring_missing φ (Equiv.swap a b) (twin_swap_preserves_adj ht) b r).trans
    (by rw [Equiv.swap_apply_right])

theorem twinSwap_missing_away (φ : ProperEdgeColouring H k) {a b v : V}
    (ht : ∀ w, H.Adj a w ↔ H.Adj b w)
    (hva : v ≠ a) (hvb : v ≠ b) (r : Fin k) :
    (twinSwapColouring φ ht).Missing v r ↔ φ.Missing v r := by
  exact (transportColouring_missing φ (Equiv.swap a b) (twin_swap_preserves_adj ht) v r).trans
    (by rw [Equiv.swap_apply_of_ne_of_ne hva hvb])

/-- Four physical interchangeable parents can realize any feasible pairing
without changing the missing sets of any other vertex. -/
theorem twin_four_assign_keep {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (htbc : ∀ w, H.Adj b w ↔ H.Adj c w)
    (htbd : ∀ w, H.Adj b w ↔ H.Adj d w)
    (φ : ProperEdgeColouring H k) {p q r s : Fin k}
    (ha : φ.Missing a p) (hb : φ.Missing b q)
    (hc : φ.Missing c r) (hd : φ.Missing d s)
    (hpairs : (p ≠ q ∧ r ≠ s) ∨ (p ≠ r ∧ q ≠ s) ∨ (p ≠ s ∧ q ≠ r)) :
    ∃ ψ : ProperEdgeColouring H k, ∃ i j l m : Fin k,
      ψ.Missing a i ∧ ψ.Missing b j ∧ ψ.Missing c l ∧ ψ.Missing d m ∧
      i ≠ j ∧ l ≠ m ∧
      (∀ v, v ≠ a → v ≠ b → v ≠ c → v ≠ d → ∀ u, ψ.Missing v u ↔ φ.Missing v u) := by
  rcases hpairs with h | h | h
  · exact ⟨φ,p,q,r,s,ha,hb,hc,hd,h.1,h.2,fun _ _ _ _ _ _ => Iff.rfl⟩
  · refine ⟨twinSwapColouring φ htbc,p,r,q,s,
      (twinSwap_missing_away φ htbc hab hac p).2 ha,
      (twinSwap_missing_left φ htbc r).2 hc,
      (twinSwap_missing_right φ htbc q).2 hb,
      (twinSwap_missing_away φ htbc hbd.symm hcd.symm s).2 hd,
      h.1,h.2,?_⟩
    intro v _ hvb hvc _ u
    exact twinSwap_missing_away φ htbc hvb hvc u
  · refine ⟨twinSwapColouring φ htbd,p,s,r,q,
      (twinSwap_missing_away φ htbd hab had p).2 ha,
      (twinSwap_missing_left φ htbd s).2 hd,
      (twinSwap_missing_away φ htbd hbc.symm hcd r).2 hc,
      (twinSwap_missing_right φ htbd q).2 hb,
      h.1,h.2.symm,?_⟩
    intro v _ hvb _ hvd u
    exact twinSwap_missing_away φ htbd hvb hvd u

/-- First assign a prescribed colour to the root parent by swapping it
with one of its twins; then pair the other four, keeping the root
and all external vertices fixed in missing colours. -/
theorem five_parent_assign_keep {a b c d e : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (htab : ∀ w, H.Adj a w ↔ H.Adj b w)
    (htcd : ∀ w, H.Adj c w ↔ H.Adj d w)
    (htce : ∀ w, H.Adj c w ↔ H.Adj e w)
    (φ : ProperEdgeColouring H k) {u r v s w : Fin k}
    (hma : φ.Missing a u) (hmb : φ.Missing b r)
    (hmc : φ.Missing c v) (hmd : φ.Missing d s) (hme : φ.Missing e w)
    (hpairs : (u ≠ v ∧ s ≠ w) ∨ (u ≠ s ∧ v ≠ w) ∨ (u ≠ w ∧ v ≠ s)) :
    ∃ ψ : ProperEdgeColouring H k, ∃ i j l m : Fin k,
      ψ.Missing a r ∧ ψ.Missing b i ∧ ψ.Missing c j ∧
      ψ.Missing d l ∧ ψ.Missing e m ∧ i ≠ j ∧ l ≠ m ∧
      (∀ z, z ≠ a → z ≠ b → z ≠ c → z ≠ d → z ≠ e →
        ∀ q, ψ.Missing z q ↔ φ.Missing z q) := by
  let φ' := twinSwapColouring φ htab
  have ha' : φ'.Missing a r := (twinSwap_missing_left φ htab r).2 hmb
  have hb' : φ'.Missing b u := (twinSwap_missing_right φ htab u).2 hma
  have hc' : φ'.Missing c v := (twinSwap_missing_away φ htab hac.symm hbc.symm v).2 hmc
  have hd' : φ'.Missing d s := (twinSwap_missing_away φ htab had.symm hbd.symm s).2 hmd
  have he' : φ'.Missing e w := (twinSwap_missing_away φ htab hae.symm hbe.symm w).2 hme
  obtain ⟨ψ,i,j,l,m,hi,hj,hl,hm,hij,hlm,hkeep⟩ :=
    twin_four_assign_keep hbc hbd hbe hcd hce hde htcd htce φ'
      hb' hc' hd' he' hpairs
  refine ⟨ψ,i,j,l,m,(hkeep a hab hac had hae r).2 ha',hi,hj,hl,hm,hij,hlm,?_⟩
  intro z hza hzb hzc hzd hze q
  exact (hkeep z hzb hzc hzd hze q).trans (twinSwap_missing_away φ htab hza hzb q)

end Main7A2
