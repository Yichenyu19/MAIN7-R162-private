import Main7A2.R30CForkFastTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fast_checked_200 : ((rows.drop 200).take 8).all checkFast = true := by decide
theorem fast_checked_208 : ((rows.drop 208).take 8).all checkFast = true := by decide
theorem fast_checked_216 : ((rows.drop 216).take 8).all checkFast = true := by decide
theorem fast_checked_224 : ((rows.drop 224).take 8).all checkFast = true := by decide
theorem fast_checked_232 : ((rows.drop 232).take 8).all checkFast = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fast_checked_200
#print axioms Main7A2.ForkOrbit.fast_checked_208
#print axioms Main7A2.ForkOrbit.fast_checked_216
#print axioms Main7A2.ForkOrbit.fast_checked_224
#print axioms Main7A2.ForkOrbit.fast_checked_232
