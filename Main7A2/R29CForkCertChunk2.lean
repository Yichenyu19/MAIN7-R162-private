import Main7A2.R29CForkCertTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fork_checked_96 : ((rows.drop 96).take 8).all checkRow = true := by decide
theorem fork_checked_104 : ((rows.drop 104).take 8).all checkRow = true := by decide
theorem fork_checked_112 : ((rows.drop 112).take 8).all checkRow = true := by decide
theorem fork_checked_120 : ((rows.drop 120).take 8).all checkRow = true := by decide
theorem fork_checked_128 : ((rows.drop 128).take 8).all checkRow = true := by decide
theorem fork_checked_136 : ((rows.drop 136).take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fork_checked_96
#print axioms Main7A2.ForkOrbit.fork_checked_104
#print axioms Main7A2.ForkOrbit.fork_checked_112
#print axioms Main7A2.ForkOrbit.fork_checked_120
#print axioms Main7A2.ForkOrbit.fork_checked_128
#print axioms Main7A2.ForkOrbit.fork_checked_136
