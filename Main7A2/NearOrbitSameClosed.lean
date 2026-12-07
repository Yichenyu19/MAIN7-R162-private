import Main7A2.NearOrbitSameChunk0
import Main7A2.NearOrbitSameChunk1
import Main7A2.NearOrbitSameChunk2
import Main7A2.NearOrbitSameChunk3
import Main7A2.NearOrbitSameCoverage
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem same_all_rows : sameRows.all sameCheckRow = true := by
  have h : sameRows = sameRows.take 8 ++ ((sameRows.drop 8).take 8) ++ ((sameRows.drop 16).take 8) ++ ((sameRows.drop 24).take 8) ++ ((sameRows.drop 32).take 8) ++ ((sameRows.drop 40).take 8) ++ ((sameRows.drop 48).take 8) ++ ((sameRows.drop 56).take 8) ++ ((sameRows.drop 64).take 8) ++ ((sameRows.drop 72).take 8) ++ ((sameRows.drop 80).take 8) ++ ((sameRows.drop 88).take 8) ++ ((sameRows.drop 96).take 8) ++ ((sameRows.drop 104).take 8) ++ ((sameRows.drop 112).take 8) ++ ((sameRows.drop 120).take 8) ++ ((sameRows.drop 128).take 8) ++ ((sameRows.drop 136).take 8) ++ ((sameRows.drop 144).take 8) ++ ((sameRows.drop 152).take 8) := by rfl
  rw [h]
  simp only [List.all_append, same_first_eight, same_rows_8, same_rows_16, same_rows_24, same_rows_32, same_rows_40, same_rows_48, same_rows_56, same_rows_64, same_rows_72, same_rows_80, same_rows_88, same_rows_96, same_rows_104, same_rows_112, same_rows_120, same_rows_128, same_rows_136, same_rows_144, same_rows_152, Bool.and_self]

theorem noOrbit_same_3_3 : NoOrbit true 3 3 := by
  apply noOrbit_of_normalized_rank true 3 3 sameRank
  intro S hv hh
  have hv' := hv
  rcases hv' with ⟨_,_,_,_,_,hz,_,hcard,_,hsame⟩
  have hznot : (1 : C) ∉ S.Z := by simpa [hh.2.1] using hz
  have hZ : S.Z ∈ sameZs := same_z_coverage S.Z (by simp) (by omega) hznot
  have hS : S = normalizedState S.m S.l S.Z S.Z := by
    calc S = normalizedState S.m S.l S.Z S.T := eq_normalizedState_of_head S hh
         _ = _ := by rw [← (hsame rfl).1]
  have hvalid : (normalizedState S.m S.l S.Z S.Z).Valid true 3 3 := hS ▸ hv
  obtain ⟨r,hr,he⟩ := same_z_checked S.Z hZ S.m S.l hvalid
  have hrS : rowState r = S := he.trans hS.symm
  have hcheck : sameRowOK r := of_decide_eq_true ((List.all_eq_true.mp same_all_rows) r hr)
  rcases hcheck with ⟨hab,hp,hw⟩
  refine ⟨rowA r,rowB r,hab,rowPivot r,hp,?_⟩
  intro K hK hroot hnext
  have hmem : K ∈ (active true).powerset := Finset.mem_powerset.mpr hK.1
  rw [hrS] at hw
  exact hw K hmem hK hroot hnext

#print axioms noOrbit_same_3_3
end Main7A2.NearOrbit
