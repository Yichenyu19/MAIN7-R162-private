import Main7A2.Lean1AllLooseLightGateway
import Main7A2.Lean2SmallTwoOneAuditLight
import Main7A2.Lean2SmallOneTwoAuditLight

/-! Independent cross-group integration audit. The density and MAIN7
root entries remain under lean1 and lean0 respectively. -/
open Main7 Finset
noncomputable section
namespace Main7A2.Lean2Equality.Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No finite order or full-layer bound is required for the
all-loose cubic branch of six-critical density. -/
theorem all_loose_bad_impossible (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : 0<(layer G 3).card)
    (hT : (tightCubics G).card=0)
    (hb : 2*edgeCount G-5*vertexCount (V:=V)≤2) : False := by
  rcases Main7A2.Lean1R1Physical.all_loose_reduced_to_mixed hc h2 hT h3 hb with h|h
  · exact one_two_critical_impossible hc h2 h.1 h.2 hT hb
  · exact two_one_critical_impossible hc h2 h.1 h.2 hT hb

theorem six_density_all_loose (hc : SixCritical G)
    (h2 : (layer G 2).card=0)
    (h3 : 0<(layer G 3).card)
    (hT : (tightCubics G).card=0) :
    3≤2*edgeCount G-5*vertexCount (V:=V) := by
  by_contra hn
  exact all_loose_bad_impossible hc h2 h3 hT (by omega)

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.all_loose_bad_impossible
#print axioms Main7A2.Lean2Equality.Physical.six_density_all_loose
