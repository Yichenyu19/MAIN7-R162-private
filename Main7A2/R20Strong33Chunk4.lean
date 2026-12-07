import Main7A2.R20QuickStrong
import Main7A2.R20QuickData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem r20_strong33_256 : ((quickPairs33.drop 256).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_264 : ((quickPairs33.drop 264).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_272 : ((quickPairs33.drop 272).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_280 : ((quickPairs33.drop 280).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_288 : ((quickPairs33.drop 288).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_296 : ((quickPairs33.drop 296).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_304 : ((quickPairs33.drop 304).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
theorem r20_strong33_312 : ((quickPairs33.drop 312).take 8).all (quickStrongCheck rows33 false 3 3) = true := by decide
end Main7A2.NearOrbit
