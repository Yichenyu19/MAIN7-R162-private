import Main7A2.R30CForkFastTest
namespace Main7A2.ForkOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fast_checked_288 : ((rows.drop 288).take 8).all checkFast = true := by decide
theorem fast_checked_296 : ((rows.drop 296).take 8).all checkFast = true := by decide
theorem fast_checked_304 : ((rows.drop 304).take 8).all checkFast = true := by decide
theorem fast_checked_312 : ((rows.drop 312).take 8).all checkFast = true := by decide
theorem fast_checked_320 : ((rows.drop 320).take 8).all checkFast = true := by decide
theorem fast_checked_328 : ((rows.drop 328).take 8).all checkFast = true := by decide
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.fast_checked_288
#print axioms Main7A2.ForkOrbit.fast_checked_296
#print axioms Main7A2.ForkOrbit.fast_checked_304
#print axioms Main7A2.ForkOrbit.fast_checked_312
#print axioms Main7A2.ForkOrbit.fast_checked_320
#print axioms Main7A2.ForkOrbit.fast_checked_328
