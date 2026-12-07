import Main7A2.R29CForkCertTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fork_checked_336 : ((rows.drop 336).take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fork_checked_336
