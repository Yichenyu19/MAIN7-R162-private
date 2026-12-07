import Main7A2.CollabPaperLibPairTransport
import Main7.DeliveryBridgeD5
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! Exact interface to Mathlib's perfect-matching representation.
Uses the algebraic round-robin construction transported from PaperLib
EdgeColoring/Factorization.lean, not a PaperLib axiom. -/

namespace Main7A2.Collab.PaperLibRoundRobin
open Main7
noncomputable section
variable {V : Type*} [Fintype V]

theorem complement_matching_colourable (G : SimpleGraph V)
    (m : ℕ) (hcard : Fintype.card V=2*m+2)
    (M : Gᶜ.Subgraph) (hM : M.IsPerfectMatching) :
    HasKColouring G (2*m) := by
  classical
  have h := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : V → V := fun v => (h v).choose
  have hadj (v : V) : M.Adj v (f v) := (h v).choose_spec.1
  have hi : Function.Involutive f := by
    intro v
    exact hM.1.eq_of_adj_left (hadj (f v)) (hadj v).symm
  have hf (v : V) : f v≠v := (M.adj_sub (hadj v)).ne.symm
  have hn (v : V) : ¬G.Adj v (f v) := by
    have hh := M.adj_sub (hadj v)
    exact hh.2
  exact colourable_of_nonadjacent_involution m G hcard f hi hf hn

theorem eight_vertex_six_critical_no_complement_matching
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hc : SixCritical G) (hcard : Fintype.card V=8)
    (M : Gᶜ.Subgraph) (hM : M.IsPerfectMatching) : False := by
  exact hc.no_six_colour (complement_matching_colourable G 3 (by omega) M hM)

end
end Main7A2.Collab.PaperLibRoundRobin
#print axioms Main7A2.Collab.PaperLibRoundRobin.complement_matching_colourable
#print axioms Main7A2.Collab.PaperLibRoundRobin.eight_vertex_six_critical_no_complement_matching
