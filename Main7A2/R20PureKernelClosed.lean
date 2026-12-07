import Main7A2.R20Strong33Chunk0
import Main7A2.R20Strong33Chunk1
import Main7A2.R20Strong33Chunk2
import Main7A2.R20Strong33Chunk3
import Main7A2.R20Strong33Chunk4
import Main7A2.R20Strong33Chunk5
import Main7A2.R20Strong33Chunk6
import Main7A2.R20Strong33Chunk7
import Main7A2.R20Strong33Chunk8
import Main7A2.R20Palette33PairCover
import Main7A2.NearOrbitSamePhysical
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem r20_strong33_all : quickPairs33.all (quickStrongCheck rows33 false 3 3) = true := by
  have h : quickPairs33 = ((quickPairs33.drop 0).take 8) ++ ((quickPairs33.drop 8).take 8) ++ ((quickPairs33.drop 16).take 8) ++ ((quickPairs33.drop 24).take 8) ++ ((quickPairs33.drop 32).take 8) ++ ((quickPairs33.drop 40).take 8) ++ ((quickPairs33.drop 48).take 8) ++ ((quickPairs33.drop 56).take 8) ++ ((quickPairs33.drop 64).take 8) ++ ((quickPairs33.drop 72).take 8) ++ ((quickPairs33.drop 80).take 8) ++ ((quickPairs33.drop 88).take 8) ++ ((quickPairs33.drop 96).take 8) ++ ((quickPairs33.drop 104).take 8) ++ ((quickPairs33.drop 112).take 8) ++ ((quickPairs33.drop 120).take 8) ++ ((quickPairs33.drop 128).take 8) ++ ((quickPairs33.drop 136).take 8) ++ ((quickPairs33.drop 144).take 8) ++ ((quickPairs33.drop 152).take 8) ++ ((quickPairs33.drop 160).take 8) ++ ((quickPairs33.drop 168).take 8) ++ ((quickPairs33.drop 176).take 8) ++ ((quickPairs33.drop 184).take 8) ++ ((quickPairs33.drop 192).take 8) ++ ((quickPairs33.drop 200).take 8) ++ ((quickPairs33.drop 208).take 8) ++ ((quickPairs33.drop 216).take 8) ++ ((quickPairs33.drop 224).take 8) ++ ((quickPairs33.drop 232).take 8) ++ ((quickPairs33.drop 240).take 8) ++ ((quickPairs33.drop 248).take 8) ++ ((quickPairs33.drop 256).take 8) ++ ((quickPairs33.drop 264).take 8) ++ ((quickPairs33.drop 272).take 8) ++ ((quickPairs33.drop 280).take 8) ++ ((quickPairs33.drop 288).take 8) ++ ((quickPairs33.drop 296).take 8) ++ ((quickPairs33.drop 304).take 8) ++ ((quickPairs33.drop 312).take 8) ++ ((quickPairs33.drop 320).take 8) ++ ((quickPairs33.drop 328).take 8) ++ ((quickPairs33.drop 336).take 8) ++ ((quickPairs33.drop 344).take 8) ++ ((quickPairs33.drop 352).take 8) ++ ((quickPairs33.drop 360).take 8) ++ ((quickPairs33.drop 368).take 8) ++ ((quickPairs33.drop 376).take 8) ++ ((quickPairs33.drop 384).take 8) ++ ((quickPairs33.drop 392).take 8) ++ ((quickPairs33.drop 400).take 8) ++ ((quickPairs33.drop 408).take 8) ++ ((quickPairs33.drop 416).take 8) ++ ((quickPairs33.drop 424).take 8) ++ ((quickPairs33.drop 432).take 8) ++ ((quickPairs33.drop 440).take 8) ++ ((quickPairs33.drop 448).take 8) ++ ((quickPairs33.drop 456).take 8) ++ ((quickPairs33.drop 464).take 8) ++ ((quickPairs33.drop 472).take 8) ++ ((quickPairs33.drop 480).take 8) ++ ((quickPairs33.drop 488).take 8) ++ ((quickPairs33.drop 496).take 8) ++ ((quickPairs33.drop 504).take 8) ++ ((quickPairs33.drop 512).take 8) ++ ((quickPairs33.drop 520).take 8) ++ ((quickPairs33.drop 528).take 8) ++ ((quickPairs33.drop 536).take 8) ++ ((quickPairs33.drop 544).take 8) ++ ((quickPairs33.drop 552).take 8) ++ ((quickPairs33.drop 560).take 8) := by rfl
  rw [h]
  simp only [List.all_append, r20_strong33_0, r20_strong33_8, r20_strong33_16, r20_strong33_24, r20_strong33_32, r20_strong33_40, r20_strong33_48, r20_strong33_56, r20_strong33_64, r20_strong33_72, r20_strong33_80, r20_strong33_88, r20_strong33_96, r20_strong33_104, r20_strong33_112, r20_strong33_120, r20_strong33_128, r20_strong33_136, r20_strong33_144, r20_strong33_152, r20_strong33_160, r20_strong33_168, r20_strong33_176, r20_strong33_184, r20_strong33_192, r20_strong33_200, r20_strong33_208, r20_strong33_216, r20_strong33_224, r20_strong33_232, r20_strong33_240, r20_strong33_248, r20_strong33_256, r20_strong33_264, r20_strong33_272, r20_strong33_280, r20_strong33_288, r20_strong33_296, r20_strong33_304, r20_strong33_312, r20_strong33_320, r20_strong33_328, r20_strong33_336, r20_strong33_344, r20_strong33_352, r20_strong33_360, r20_strong33_368, r20_strong33_376, r20_strong33_384, r20_strong33_392, r20_strong33_400, r20_strong33_408, r20_strong33_416, r20_strong33_424, r20_strong33_432, r20_strong33_440, r20_strong33_448, r20_strong33_456, r20_strong33_464, r20_strong33_472, r20_strong33_480, r20_strong33_488, r20_strong33_496, r20_strong33_504, r20_strong33_512, r20_strong33_520, r20_strong33_528, r20_strong33_536, r20_strong33_544, r20_strong33_552, r20_strong33_560, Bool.and_self]

theorem noOrbit_distinct_3_3 : NoOrbit false 3 3 := by
  apply noOrbit_of_palette_checked_rows rows33 pal33Pairs false 3 3
  · exact quick_strong_zip_sound rows33 rows33 false 3 3 closed33 (by decide) r20_strong33_all
  · exact pal33_covered
  · exact r20_pal33_pair_cover

theorem pure_367_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G :=
  pure_edge_bound_of_distinct_certificate hc hd noOrbit_distinct_3_3

#print axioms noOrbit_distinct_3_3
#print axioms pure_367_edge_bound
end Main7A2.NearOrbit
