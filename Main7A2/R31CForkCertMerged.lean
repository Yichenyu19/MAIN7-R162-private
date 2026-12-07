import Main7A2.R29CForkCertChunk0
import Main7A2.R29CForkCertChunk1
import Main7A2.R29CForkCertChunk2
import Main7A2.R29CForkCertChunk3
import Main7A2.R31CForkOrderOpaqueBridge
import Main7A2.R30CForkFastChunk4
import Main7A2.R30CForkFastChunk5
import Main7A2.R30CForkFastChunk6
import Main7A2.R29CForkCertChunk7
namespace Main7A2.ForkOrbit
set_option maxHeartbeats 500000
set_option maxRecDepth 100000
theorem slice_mem (n : Nat) (r : Row) (h : r ∈ (rows.drop n).take 8) : r ∈ rows := by
  have h' : r ∈ rows.drop n := by
    rw [← List.take_append_drop 8 (rows.drop n)]
    exact List.mem_append.mpr (Or.inl h)
  rw [← List.take_append_drop n rows]
  exact List.mem_append.mpr (Or.inr h')

theorem fork_checked_192 : ((rows.drop 192).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 192) fast_checked_192

theorem fork_checked_200 : ((rows.drop 200).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 200) fast_checked_200

theorem fork_checked_208 : ((rows.drop 208).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 208) fast_checked_208

theorem fork_checked_216 : ((rows.drop 216).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 216) fast_checked_216

theorem fork_checked_224 : ((rows.drop 224).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 224) fast_checked_224

theorem fork_checked_232 : ((rows.drop 232).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 232) fast_checked_232

theorem fork_checked_240 : ((rows.drop 240).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 240) fast_checked_240

theorem fork_checked_248 : ((rows.drop 248).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 248) fast_checked_248

theorem fork_checked_256 : ((rows.drop 256).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 256) fast_checked_256

theorem fork_checked_264 : ((rows.drop 264).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 264) fast_checked_264

theorem fork_checked_272 : ((rows.drop 272).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 272) fast_checked_272

theorem fork_checked_280 : ((rows.drop 280).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 280) fast_checked_280

theorem fork_checked_288 : ((rows.drop 288).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 288) fast_checked_288

theorem fork_checked_296 : ((rows.drop 296).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 296) fast_checked_296

theorem fork_checked_304 : ((rows.drop 304).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 304) fast_checked_304

theorem fork_checked_312 : ((rows.drop 312).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 312) fast_checked_312

theorem fork_checked_320 : ((rows.drop 320).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 320) fast_checked_320

theorem fork_checked_328 : ((rows.drop 328).take 8).all checkRow = true :=
  checkedFast_slice _ (slice_mem 328) fast_checked_328

theorem checked_all : rows.all checkRow = true := by
  have he : rows = ((rows.drop 0).take 8) ++ ((rows.drop 8).take 8) ++ ((rows.drop 16).take 8) ++ ((rows.drop 24).take 8) ++ ((rows.drop 32).take 8) ++ ((rows.drop 40).take 8) ++ ((rows.drop 48).take 8) ++ ((rows.drop 56).take 8) ++ ((rows.drop 64).take 8) ++ ((rows.drop 72).take 8) ++ ((rows.drop 80).take 8) ++ ((rows.drop 88).take 8) ++ ((rows.drop 96).take 8) ++ ((rows.drop 104).take 8) ++ ((rows.drop 112).take 8) ++ ((rows.drop 120).take 8) ++ ((rows.drop 128).take 8) ++ ((rows.drop 136).take 8) ++ ((rows.drop 144).take 8) ++ ((rows.drop 152).take 8) ++ ((rows.drop 160).take 8) ++ ((rows.drop 168).take 8) ++ ((rows.drop 176).take 8) ++ ((rows.drop 184).take 8) ++ ((rows.drop 192).take 8) ++ ((rows.drop 200).take 8) ++ ((rows.drop 208).take 8) ++ ((rows.drop 216).take 8) ++ ((rows.drop 224).take 8) ++ ((rows.drop 232).take 8) ++ ((rows.drop 240).take 8) ++ ((rows.drop 248).take 8) ++ ((rows.drop 256).take 8) ++ ((rows.drop 264).take 8) ++ ((rows.drop 272).take 8) ++ ((rows.drop 280).take 8) ++ ((rows.drop 288).take 8) ++ ((rows.drop 296).take 8) ++ ((rows.drop 304).take 8) ++ ((rows.drop 312).take 8) ++ ((rows.drop 320).take 8) ++ ((rows.drop 328).take 8) ++ ((rows.drop 336).take 8) := by rfl
  rw [he]
  simp only [List.all_append,fork_checked_0,fork_checked_8,fork_checked_16,fork_checked_24,fork_checked_32,fork_checked_40,fork_checked_48,fork_checked_56,fork_checked_64,fork_checked_72,fork_checked_80,fork_checked_88,fork_checked_96,fork_checked_104,fork_checked_112,fork_checked_120,fork_checked_128,fork_checked_136,fork_checked_144,fork_checked_152,fork_checked_160,fork_checked_168,fork_checked_176,fork_checked_184,fork_checked_192,fork_checked_200,fork_checked_208,fork_checked_216,fork_checked_224,fork_checked_232,fork_checked_240,fork_checked_248,fork_checked_256,fork_checked_264,fork_checked_272,fork_checked_280,fork_checked_288,fork_checked_296,fork_checked_304,fork_checked_312,fork_checked_320,fork_checked_328,fork_checked_336,Bool.and_self]
theorem rows_checked : ∀ r ∈ rows, rowOK r := by
  intro r hr
  exact of_decide_eq_true ((List.all_eq_true.mp checked_all) r hr)
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.rows_checked
