import Main7A2.R29CForkCertTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fork_checked_144 : ((rows.drop 144).take 8).all checkRow = true := by decide
theorem fork_checked_152 : ((rows.drop 152).take 8).all checkRow = true := by decide
theorem fork_checked_160 : ((rows.drop 160).take 8).all checkRow = true := by decide
theorem fork_checked_168 : ((rows.drop 168).take 8).all checkRow = true := by decide
theorem fork_checked_176 : ((rows.drop 176).take 8).all checkRow = true := by decide
theorem fork_checked_184 : ((rows.drop 184).take 8).all checkRow = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fork_checked_144
#print axioms Main7A2.ForkOrbit.fork_checked_152
#print axioms Main7A2.ForkOrbit.fork_checked_160
#print axioms Main7A2.ForkOrbit.fork_checked_168
#print axioms Main7A2.ForkOrbit.fork_checked_176
#print axioms Main7A2.ForkOrbit.fork_checked_184
