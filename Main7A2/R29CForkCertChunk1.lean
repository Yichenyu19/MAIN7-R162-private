import Main7A2.R29CForkCertTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fork_checked_48 : ((rows.drop 48).take 8).all checkRow = true := by decide
theorem fork_checked_56 : ((rows.drop 56).take 8).all checkRow = true := by decide
theorem fork_checked_64 : ((rows.drop 64).take 8).all checkRow = true := by decide
theorem fork_checked_72 : ((rows.drop 72).take 8).all checkRow = true := by decide
theorem fork_checked_80 : ((rows.drop 80).take 8).all checkRow = true := by decide
theorem fork_checked_88 : ((rows.drop 88).take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fork_checked_48
#print axioms Main7A2.ForkOrbit.fork_checked_56
#print axioms Main7A2.ForkOrbit.fork_checked_64
#print axioms Main7A2.ForkOrbit.fork_checked_72
#print axioms Main7A2.ForkOrbit.fork_checked_80
#print axioms Main7A2.ForkOrbit.fork_checked_88
