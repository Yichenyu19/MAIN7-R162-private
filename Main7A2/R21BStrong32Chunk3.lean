import Main7A2.R21BQuickData32
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r21b_strong32_192 : ((r21bQuickPairs32.drop 192).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_200 : ((r21bQuickPairs32.drop 200).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_208 : ((r21bQuickPairs32.drop 208).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_216 : ((r21bQuickPairs32.drop 216).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_224 : ((r21bQuickPairs32.drop 224).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_232 : ((r21bQuickPairs32.drop 232).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_240 : ((r21bQuickPairs32.drop 240).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
theorem r21b_strong32_248 : ((r21bQuickPairs32.drop 248).take 8).all (quickStrongCheck rows32 false 3 2) = true := by decide
end Main7A2.NearOrbit
