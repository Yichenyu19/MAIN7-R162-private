import Main7A2.NearOrbitSameChecker
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem same_rows_80 : ((sameRows.drop 80).take 8).all sameCheckRow = true := by decide
theorem same_rows_88 : ((sameRows.drop 88).take 8).all sameCheckRow = true := by decide
theorem same_rows_96 : ((sameRows.drop 96).take 8).all sameCheckRow = true := by decide
theorem same_rows_104 : ((sameRows.drop 104).take 8).all sameCheckRow = true := by decide
theorem same_rows_112 : ((sameRows.drop 112).take 8).all sameCheckRow = true := by decide
end Main7A2.NearOrbit
