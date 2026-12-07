import Main7A2.Lean2AllLooseAssemblyAudit
import Main7A2.Lean2TightCubicDensityLight
open Main7 Finset
noncomputable section
namespace Main7A2.Lean2Equality.Physical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Entire cubic branch, now independent of historical cache or
order/population bounds. -/
theorem six_density_zero_two_positive_three (hc : SixCritical G)
    (h2 : (layer G 2).card=0) (h3 : 0<(layer G 3).card) :
    3≤2*edgeCount G-5*vertexCount (V:=V) := by
  by_contra hn
  have hb : 2*edgeCount G-5*vertexCount (V:=V)≤2 := by omega
  exact all_loose_bad_impossible hc h2 h3 (bad_density_no_tight_cubic hc h2 hb) hb

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.six_density_zero_two_positive_three
