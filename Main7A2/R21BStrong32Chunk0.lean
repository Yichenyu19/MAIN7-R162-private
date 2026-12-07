import Main7A2.R21BQuickData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_strong32_0 : ((r21bQuickPairs32.drop 0).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_8 : ((r21bQuickPairs32.drop 8).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_16 : ((r21bQuickPairs32.drop 16).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_24 : ((r21bQuickPairs32.drop 24).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_32 : ((r21bQuickPairs32.drop 32).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_40 : ((r21bQuickPairs32.drop 40).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_48 : ((r21bQuickPairs32.drop 48).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_56 : ((r21bQuickPairs32.drop 56).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
end Main7A2.NearOrbit
