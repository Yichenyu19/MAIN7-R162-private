import Main7A2.R20QuickStrong
import Main7A2.R20QuickData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_strong33_128 : ((quickPairs33.drop 128).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_136 : ((quickPairs33.drop 136).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_144 : ((quickPairs33.drop 144).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_152 : ((quickPairs33.drop 152).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_160 : ((quickPairs33.drop 160).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_168 : ((quickPairs33.drop 168).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_176 : ((quickPairs33.drop 176).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_184 : ((quickPairs33.drop 184).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
end Main7A2.NearOrbit
