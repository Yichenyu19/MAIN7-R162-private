import Main7A2.R29CForkCertTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fork_checked_0 : ((rows.drop 0).take 8).all checkRow = true := by decide
theorem fork_checked_8 : ((rows.drop 8).take 8).all checkRow = true := by decide
theorem fork_checked_16 : ((rows.drop 16).take 8).all checkRow = true := by decide
theorem fork_checked_24 : ((rows.drop 24).take 8).all checkRow = true := by decide
theorem fork_checked_32 : ((rows.drop 32).take 8).all checkRow = true := by decide
theorem fork_checked_40 : ((rows.drop 40).take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fork_checked_0
#print axioms Main7A2.ForkOrbit.fork_checked_8
#print axioms Main7A2.ForkOrbit.fork_checked_16
#print axioms Main7A2.ForkOrbit.fork_checked_24
#print axioms Main7A2.ForkOrbit.fork_checked_32
#print axioms Main7A2.ForkOrbit.fork_checked_40
