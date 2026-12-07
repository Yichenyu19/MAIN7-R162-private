import Main7A2.R30CForkFastLookup
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fast_checked_192 : ((rows.drop 192).take 8).all checkFast = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fast_checked_192
