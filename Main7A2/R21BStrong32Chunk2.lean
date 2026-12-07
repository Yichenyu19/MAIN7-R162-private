import Main7A2.R21BQuickData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_strong32_128 : ((r21bQuickPairs32.drop 128).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_136 : ((r21bQuickPairs32.drop 136).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_144 : ((r21bQuickPairs32.drop 144).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_152 : ((r21bQuickPairs32.drop 152).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_160 : ((r21bQuickPairs32.drop 160).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_168 : ((r21bQuickPairs32.drop 168).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_176 : ((r21bQuickPairs32.drop 176).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_184 : ((r21bQuickPairs32.drop 184).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
end Main7A2.NearOrbit
