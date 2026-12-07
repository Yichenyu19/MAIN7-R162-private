import Main7A2.R22CQuickData52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r22c_strong52_128 : ((r22cQuickPairs52.drop 128).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_136 : ((r22cQuickPairs52.drop 136).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_144 : ((r22cQuickPairs52.drop 144).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_152 : ((r22cQuickPairs52.drop 152).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_160 : ((r22cQuickPairs52.drop 160).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_168 : ((r22cQuickPairs52.drop 168).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_176 : ((r22cQuickPairs52.drop 176).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
theorem r22c_strong52_184 : ((r22cQuickPairs52.drop 184).take 8).all (quickStrongCheck rows52 false 5 2) = true := by decide
end Main7A2.NearOrbit
