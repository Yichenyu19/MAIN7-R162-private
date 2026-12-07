import Main7A2.R21BQuickData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_strong32_256 : ((r21bQuickPairs32.drop 256).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_264 : ((r21bQuickPairs32.drop 264).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_272 : ((r21bQuickPairs32.drop 272).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
end Main7A2.NearOrbit
