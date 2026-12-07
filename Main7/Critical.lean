import Main7.EdgeColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Main7

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact finite-simple `7`-critical interface used by the manuscript.
Simplicity is built into `SimpleGraph`. -/
structure SevenCritical (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  connected : G.Connected
  max_degree_le : ∀ v : V, G.degree v ≤ 7
  has_degree_seven : ∃ v : V, G.degree v = 7
  no_seven_colour : ¬ HasKColouring G 7
  edge_deletion_seven_colour :
    ∀ {v w : V}, (h : G.Adj v w) →
      HasKColouring (G.deleteEdges ({s(v, w)} : Set (Sym2 V))) 7

end

end Main7
