import Main7A2.R21BQuickData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_strong32_64 : ((r21bQuickPairs32.drop 64).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_72 : ((r21bQuickPairs32.drop 72).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_80 : ((r21bQuickPairs32.drop 80).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_88 : ((r21bQuickPairs32.drop 88).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_96 : ((r21bQuickPairs32.drop 96).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_104 : ((r21bQuickPairs32.drop 104).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_112 : ((r21bQuickPairs32.drop 112).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_120 : ((r21bQuickPairs32.drop 120).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
end Main7A2.NearOrbit
