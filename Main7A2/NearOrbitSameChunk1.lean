import Main7A2.NearOrbitSameChecker
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem same_rows_40 : ((sameRows.drop 40).take 8).all sameCheckRow = true := by decide
theorem same_rows_48 : ((sameRows.drop 48).take 8).all sameCheckRow = true := by decide
theorem same_rows_56 : ((sameRows.drop 56).take 8).all sameCheckRow = true := by decide
theorem same_rows_64 : ((sameRows.drop 64).take 8).all sameCheckRow = true := by decide
theorem same_rows_72 : ((sameRows.drop 72).take 8).all sameCheckRow = true := by decide
end Main7A2.NearOrbit
