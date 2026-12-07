import Main7A2.NearOrbitSameChecker
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem same_rows_8 : ((sameRows.drop 8).take 8).all sameCheckRow = true := by decide
theorem same_rows_16 : ((sameRows.drop 16).take 8).all sameCheckRow = true := by decide
theorem same_rows_24 : ((sameRows.drop 24).take 8).all sameCheckRow = true := by decide
theorem same_rows_32 : ((sameRows.drop 32).take 8).all sameCheckRow = true := by decide
end Main7A2.NearOrbit
