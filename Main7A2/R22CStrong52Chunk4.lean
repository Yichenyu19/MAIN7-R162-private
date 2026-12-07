import Main7A2.R22CQuickData52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong52_256 : ((r22cQuickPairs52.drop 256).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_264 : ((r22cQuickPairs52.drop 264).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_272 : ((r22cQuickPairs52.drop 272).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
end Main7A2.NearOrbit
