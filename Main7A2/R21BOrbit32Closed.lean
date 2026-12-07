import Main7A2.R21BStrong32Chunk0
import Main7A2.R21BStrong32Chunk1
import Main7A2.R21BStrong32Chunk2
import Main7A2.R21BStrong32Chunk3
import Main7A2.R21BStrong32Chunk4
import Main7A2.R21BPalette32PairCover
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r21b_strong32_all : r21bQuickPairs32.all (quickStrongCheck rows32 false 3 2) = true := by
  have h : r21bQuickPairs32 = ((r21bQuickPairs32.drop 0).take 8) ++ ((r21bQuickPairs32.drop 8).take 8) ++ ((r21bQuickPairs32.drop 16).take 8) ++ ((r21bQuickPairs32.drop 24).take 8) ++ ((r21bQuickPairs32.drop 32).take 8) ++ ((r21bQuickPairs32.drop 40).take 8) ++ ((r21bQuickPairs32.drop 48).take 8) ++ ((r21bQuickPairs32.drop 56).take 8) ++ ((r21bQuickPairs32.drop 64).take 8) ++ ((r21bQuickPairs32.drop 72).take 8) ++ ((r21bQuickPairs32.drop 80).take 8) ++ ((r21bQuickPairs32.drop 88).take 8) ++ ((r21bQuickPairs32.drop 96).take 8) ++ ((r21bQuickPairs32.drop 104).take 8) ++ ((r21bQuickPairs32.drop 112).take 8) ++ ((r21bQuickPairs32.drop 120).take 8) ++ ((r21bQuickPairs32.drop 128).take 8) ++ ((r21bQuickPairs32.drop 136).take 8) ++ ((r21bQuickPairs32.drop 144).take 8) ++ ((r21bQuickPairs32.drop 152).take 8) ++ ((r21bQuickPairs32.drop 160).take 8) ++ ((r21bQuickPairs32.drop 168).take 8) ++ ((r21bQuickPairs32.drop 176).take 8) ++ ((r21bQuickPairs32.drop 184).take 8) ++ ((r21bQuickPairs32.drop 192).take 8) ++ ((r21bQuickPairs32.drop 200).take 8) ++ ((r21bQuickPairs32.drop 208).take 8) ++ ((r21bQuickPairs32.drop 216).take 8) ++ ((r21bQuickPairs32.drop 224).take 8) ++ ((r21bQuickPairs32.drop 232).take 8) ++ ((r21bQuickPairs32.drop 240).take 8) ++ ((r21bQuickPairs32.drop 248).take 8) ++ ((r21bQuickPairs32.drop 256).take 8) ++ ((r21bQuickPairs32.drop 264).take 8) ++ ((r21bQuickPairs32.drop 272).take 8) := by rfl
  rw [h]
  simp only [List.all_append, r21b_strong32_0, r21b_strong32_8, r21b_strong32_16, r21b_strong32_24, r21b_strong32_32, r21b_strong32_40, r21b_strong32_48, r21b_strong32_56, r21b_strong32_64, r21b_strong32_72, r21b_strong32_80, r21b_strong32_88, r21b_strong32_96, r21b_strong32_104, r21b_strong32_112, r21b_strong32_120, r21b_strong32_128, r21b_strong32_136, r21b_strong32_144, r21b_strong32_152, r21b_strong32_160, r21b_strong32_168, r21b_strong32_176, r21b_strong32_184, r21b_strong32_192, r21b_strong32_200, r21b_strong32_208, r21b_strong32_216, r21b_strong32_224, r21b_strong32_232, r21b_strong32_240, r21b_strong32_248, r21b_strong32_256, r21b_strong32_264, r21b_strong32_272, Bool.and_self]

theorem r21b_noOrbit_distinct_3_2 : NoOrbit false 3 2 := by
  apply noOrbit_of_palette_checked_rows rows32 r21bPal32Pairs false 3 2
  · exact quick_strong_zip_sound rows32 rows32 false 3 2 r21bClosed32 (by decide) r21b_strong32_all
  · exact r21b_pal32_covered
  · exact r21b_pal32_pair_cover
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r21b_noOrbit_distinct_3_2
