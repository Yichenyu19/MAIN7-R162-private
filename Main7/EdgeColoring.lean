import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace Main7

noncomputable section

variable {V : Type*}

/-- A colour is assigned to each oriented proof of an undirected edge.
`symmetric` below ensures the value is independent of orientation. -/
def EdgeColour (G : SimpleGraph V) (k : ℕ) :=
  ∀ ⦃v w : V⦄, G.Adj v w → Fin k

structure ProperEdgeColouring (G : SimpleGraph V) (k : ℕ) where
  colour : EdgeColour G k
  symmetric : ∀ {v w : V} (h : G.Adj v w), colour h = colour h.symm
  proper : ∀ {v w x : V} (hvw : G.Adj v w) (hvx : G.Adj v x),
    w ≠ x → colour hvw ≠ colour hvx

def HasKColouring (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty (ProperEdgeColouring G k)

end

end Main7
