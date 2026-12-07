import Main7A2.R30CForkFastTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fast_checked_240 : ((rows.drop 240).take 8).all checkFast = true := by decide
theorem fast_checked_248 : ((rows.drop 248).take 8).all checkFast = true := by decide
theorem fast_checked_256 : ((rows.drop 256).take 8).all checkFast = true := by decide
theorem fast_checked_264 : ((rows.drop 264).take 8).all checkFast = true := by decide
theorem fast_checked_272 : ((rows.drop 272).take 8).all checkFast = true := by decide
theorem fast_checked_280 : ((rows.drop 280).take 8).all checkFast = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fast_checked_240
#print axioms Main7A2.ForkOrbit.fast_checked_248
#print axioms Main7A2.ForkOrbit.fast_checked_256
#print axioms Main7A2.ForkOrbit.fast_checked_264
#print axioms Main7A2.ForkOrbit.fast_checked_272
#print axioms Main7A2.ForkOrbit.fast_checked_280
