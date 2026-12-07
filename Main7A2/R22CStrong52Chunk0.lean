import Main7A2.R22CQuickData52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong52_0 : ((r22cQuickPairs52.drop 0).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_8 : ((r22cQuickPairs52.drop 8).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_16 : ((r22cQuickPairs52.drop 16).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_24 : ((r22cQuickPairs52.drop 24).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_32 : ((r22cQuickPairs52.drop 32).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_40 : ((r22cQuickPairs52.drop 40).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_48 : ((r22cQuickPairs52.drop 48).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_56 : ((r22cQuickPairs52.drop 56).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
end Main7A2.NearOrbit
