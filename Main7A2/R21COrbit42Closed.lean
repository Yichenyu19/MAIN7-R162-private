import Main7A2.R21CStrong42Chunk0
import Main7A2.R21CStrong42Chunk1
import Main7A2.R21CStrong42Chunk2
import Main7A2.R21CStrong42Chunk3
import Main7A2.R21CStrong42Chunk4
import Main7A2.R21CStrong42Chunk5
import Main7A2.R21CPalette42PairCover
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r21c_strong42_all : r21cQuickPairs42.all (quickStrongCheck rows42 false 4 2) = true := by
  have h : r21cQuickPairs42 = ((r21cQuickPairs42.drop 0).take 8) ++ ((r21cQuickPairs42.drop 8).take 8) ++ ((r21cQuickPairs42.drop 16).take 8) ++ ((r21cQuickPairs42.drop 24).take 8) ++ ((r21cQuickPairs42.drop 32).take 8) ++ ((r21cQuickPairs42.drop 40).take 8) ++ ((r21cQuickPairs42.drop 48).take 8) ++ ((r21cQuickPairs42.drop 56).take 8) ++ ((r21cQuickPairs42.drop 64).take 8) ++ ((r21cQuickPairs42.drop 72).take 8) ++ ((r21cQuickPairs42.drop 80).take 8) ++ ((r21cQuickPairs42.drop 88).take 8) ++ ((r21cQuickPairs42.drop 96).take 8) ++ ((r21cQuickPairs42.drop 104).take 8) ++ ((r21cQuickPairs42.drop 112).take 8) ++ ((r21cQuickPairs42.drop 120).take 8) ++ ((r21cQuickPairs42.drop 128).take 8) ++ ((r21cQuickPairs42.drop 136).take 8) ++ ((r21cQuickPairs42.drop 144).take 8) ++ ((r21cQuickPairs42.drop 152).take 8) ++ ((r21cQuickPairs42.drop 160).take 8) ++ ((r21cQuickPairs42.drop 168).take 8) ++ ((r21cQuickPairs42.drop 176).take 8) ++ ((r21cQuickPairs42.drop 184).take 8) ++ ((r21cQuickPairs42.drop 192).take 8) ++ ((r21cQuickPairs42.drop 200).take 8) ++ ((r21cQuickPairs42.drop 208).take 8) ++ ((r21cQuickPairs42.drop 216).take 8) ++ ((r21cQuickPairs42.drop 224).take 8) ++ ((r21cQuickPairs42.drop 232).take 8) ++ ((r21cQuickPairs42.drop 240).take 8) ++ ((r21cQuickPairs42.drop 248).take 8) ++ ((r21cQuickPairs42.drop 256).take 8) ++ ((r21cQuickPairs42.drop 264).take 8) ++ ((r21cQuickPairs42.drop 272).take 8) ++ ((r21cQuickPairs42.drop 280).take 8) ++ ((r21cQuickPairs42.drop 288).take 8) ++ ((r21cQuickPairs42.drop 296).take 8) ++ ((r21cQuickPairs42.drop 304).take 8) ++ ((r21cQuickPairs42.drop 312).take 8) ++ ((r21cQuickPairs42.drop 320).take 8) ++ ((r21cQuickPairs42.drop 328).take 8) := by rfl
  rw [h]
  simp only [List.all_append, r21c_strong42_0, r21c_strong42_8, r21c_strong42_16, r21c_strong42_24, r21c_strong42_32, r21c_strong42_40, r21c_strong42_48, r21c_strong42_56, r21c_strong42_64, r21c_strong42_72, r21c_strong42_80, r21c_strong42_88, r21c_strong42_96, r21c_strong42_104, r21c_strong42_112, r21c_strong42_120, r21c_strong42_128, r21c_strong42_136, r21c_strong42_144, r21c_strong42_152, r21c_strong42_160, r21c_strong42_168, r21c_strong42_176, r21c_strong42_184, r21c_strong42_192, r21c_strong42_200, r21c_strong42_208, r21c_strong42_216, r21c_strong42_224, r21c_strong42_232, r21c_strong42_240, r21c_strong42_248, r21c_strong42_256, r21c_strong42_264, r21c_strong42_272, r21c_strong42_280, r21c_strong42_288, r21c_strong42_296, r21c_strong42_304, r21c_strong42_312, r21c_strong42_320, r21c_strong42_328, Bool.and_self]

theorem r21c_noOrbit_distinct_4_2 : NoOrbit false 4 2 := by
  apply noOrbit_of_palette_checked_rows rows42 r21cPal42Pairs false 4 2
  · exact quick_strong_zip_sound rows42 rows42 false 4 2 r21cClosed42 (by decide) r21c_strong42_all
  · exact r21c_pal42_covered
  · exact r21c_pal42_pair_cover
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r21c_noOrbit_distinct_4_2
