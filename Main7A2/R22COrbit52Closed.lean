import Main7A2.R22CStrong52Chunk0
import Main7A2.R22CStrong52Chunk1
import Main7A2.R22CStrong52Chunk2
import Main7A2.R22CStrong52Chunk3
import Main7A2.R22CStrong52Chunk4
import Main7A2.R22CPalette52PairCover
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r22c_strong52_all : r22cQuickPairs52.all (quickStrongCheck rows52 false 5 2) = true := by
  have h : r22cQuickPairs52 = ((r22cQuickPairs52.drop 0).take 8) ++ ((r22cQuickPairs52.drop 8).take 8) ++ ((r22cQuickPairs52.drop 16).take 8) ++ ((r22cQuickPairs52.drop 24).take 8) ++ ((r22cQuickPairs52.drop 32).take 8) ++ ((r22cQuickPairs52.drop 40).take 8) ++ ((r22cQuickPairs52.drop 48).take 8) ++ ((r22cQuickPairs52.drop 56).take 8) ++ ((r22cQuickPairs52.drop 64).take 8) ++ ((r22cQuickPairs52.drop 72).take 8) ++ ((r22cQuickPairs52.drop 80).take 8) ++ ((r22cQuickPairs52.drop 88).take 8) ++ ((r22cQuickPairs52.drop 96).take 8) ++ ((r22cQuickPairs52.drop 104).take 8) ++ ((r22cQuickPairs52.drop 112).take 8) ++ ((r22cQuickPairs52.drop 120).take 8) ++ ((r22cQuickPairs52.drop 128).take 8) ++ ((r22cQuickPairs52.drop 136).take 8) ++ ((r22cQuickPairs52.drop 144).take 8) ++ ((r22cQuickPairs52.drop 152).take 8) ++ ((r22cQuickPairs52.drop 160).take 8) ++ ((r22cQuickPairs52.drop 168).take 8) ++ ((r22cQuickPairs52.drop 176).take 8) ++ ((r22cQuickPairs52.drop 184).take 8) ++ ((r22cQuickPairs52.drop 192).take 8) ++ ((r22cQuickPairs52.drop 200).take 8) ++ ((r22cQuickPairs52.drop 208).take 8) ++ ((r22cQuickPairs52.drop 216).take 8) ++ ((r22cQuickPairs52.drop 224).take 8) ++ ((r22cQuickPairs52.drop 232).take 8) ++ ((r22cQuickPairs52.drop 240).take 8) ++ ((r22cQuickPairs52.drop 248).take 8) ++ ((r22cQuickPairs52.drop 256).take 8) ++ ((r22cQuickPairs52.drop 264).take 8) ++ ((r22cQuickPairs52.drop 272).take 8) := by rfl
  rw [h]
  simp only [List.all_append, r22c_strong52_0, r22c_strong52_8, r22c_strong52_16, r22c_strong52_24, r22c_strong52_32, r22c_strong52_40, r22c_strong52_48, r22c_strong52_56, r22c_strong52_64, r22c_strong52_72, r22c_strong52_80, r22c_strong52_88, r22c_strong52_96, r22c_strong52_104, r22c_strong52_112, r22c_strong52_120, r22c_strong52_128, r22c_strong52_136, r22c_strong52_144, r22c_strong52_152, r22c_strong52_160, r22c_strong52_168, r22c_strong52_176, r22c_strong52_184, r22c_strong52_192, r22c_strong52_200, r22c_strong52_208, r22c_strong52_216, r22c_strong52_224, r22c_strong52_232, r22c_strong52_240, r22c_strong52_248, r22c_strong52_256, r22c_strong52_264, r22c_strong52_272, Bool.and_self]

theorem r22c_noOrbit_distinct_5_2 : NoOrbit false 5 2 := by
  apply noOrbit_of_palette_checked_rows rows52 r22cPal52Pairs false 5 2
  · exact quick_strong_zip_sound rows52 rows52 false 5 2 r22cClosed52 (by decide) r22c_strong52_all
  · exact r22c_pal52_covered
  · exact r22c_pal52_pair_cover
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_noOrbit_distinct_5_2
