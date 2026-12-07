import Main7A2.CollabOneTwoFourClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The bounded six-critical density obstruction cannot have exactly one two-vertex. -/
theorem one_two_impossible (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  rcases one_two_five_population hc h2 hQ hbad with h|h|h
  · exact one_two_zero_impossible hc h2 hQ hbad h
  · exact one_two_two_fives_impossible hc h2 hQ hbad h
  · exact one_two_four_fives_impossible hc h2 hQ hbad h
end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_impossible
