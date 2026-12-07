import Main7A2.R23CLongGate
import Main7A2.R22COrbit43Closed

open Main7 Finset
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- All allowed endpoint degree and identity cases of the physical
non-tight full long-path gate. No certificate hypothesis remains. -/
theorem r23c_long_gate (hc : SevenCritical G) : NonTightFullLongGate G :=
  r23c_long_gate_of_43 hc r22c_noOrbit_distinct_4_3

end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r23c_long_gate
