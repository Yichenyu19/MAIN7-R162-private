import Main7A2.Lean1R143FinalCertified

open Main7
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem main7_release_check (hc : SevenCritical G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  Main7A2.Lean1R143.main7_verified hc

#check Main7A2.Lean1R143.main7_verified
#print Main7.SevenCritical
#print Main7.vertexCount
#print Main7.edgeCount
#print axioms main7_release_check
