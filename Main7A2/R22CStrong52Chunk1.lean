import Main7A2.R22CQuickData52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong52_64 : ((r22cQuickPairs52.drop 64).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_72 : ((r22cQuickPairs52.drop 72).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_80 : ((r22cQuickPairs52.drop 80).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_88 : ((r22cQuickPairs52.drop 88).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_96 : ((r22cQuickPairs52.drop 96).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_104 : ((r22cQuickPairs52.drop 104).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_112 : ((r22cQuickPairs52.drop 112).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_120 : ((r22cQuickPairs52.drop 120).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
end Main7A2.NearOrbit
