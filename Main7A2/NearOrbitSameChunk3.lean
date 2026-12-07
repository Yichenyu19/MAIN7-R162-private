import Main7A2.NearOrbitSameChecker
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem same_rows_120 : ((sameRows.drop 120).take 8).all sameCheckRow = true := by decide
theorem same_rows_128 : ((sameRows.drop 128).take 8).all sameCheckRow = true := by decide
theorem same_rows_136 : ((sameRows.drop 136).take 8).all sameCheckRow = true := by decide
theorem same_rows_144 : ((sameRows.drop 144).take 8).all sameCheckRow = true := by decide
theorem same_rows_152 : ((sameRows.drop 152).take 8).all sameCheckRow = true := by decide
end Main7A2.NearOrbit
