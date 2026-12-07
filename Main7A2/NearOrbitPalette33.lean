import Main7A2.NearOrbitPaletteCover
import Main7A2.NearOrbitCertData33
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pal33Zs : List (Finset C) := [{0,2,3,4},{0,2,3,5},{0,2,4,5},{0,3,4,5},{2,3,4,5},{0,2,3,6},{0,2,4,6},{0,3,4,6},{2,3,4,6},{0,2,5,6},{0,3,5,6},{2,3,5,6},{0,4,5,6},{2,4,5,6},{3,4,5,6}]
def pal33Ts : List (Finset C) := [{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4},{0,1,2,5},{0,1,3,5},{0,2,3,5},{1,2,3,5},{0,1,4,5},{0,2,4,5},{1,2,4,5},{0,3,4,5},{1,3,4,5},{2,3,4,5},{0,1,2,6},{0,1,3,6},{0,2,3,6},{1,2,3,6},{0,1,4,6},{0,2,4,6},{1,2,4,6},{0,3,4,6},{1,3,4,6},{2,3,4,6},{0,1,5,6},{0,2,5,6},{1,2,5,6},{0,3,5,6},{1,3,5,6},{2,3,5,6},{0,4,5,6},{1,4,5,6},{2,4,5,6},{3,4,5,6}]
def pal33Pairs : List PalettePair := [({0,2,5,6},{0,1,2,6}),
({0,2,5,6},{0,1,5,6}),
({0,2,5,6},{0,2,5,6}),
({0,2,5,6},{1,2,5,6}),
({0,2,5,6},{0,1,2,4}),
({0,2,5,6},{0,1,4,6}),
({0,2,5,6},{0,2,4,6}),
({0,2,5,6},{1,2,4,6}),
({0,2,5,6},{0,4,5,6}),
({0,2,5,6},{1,4,5,6}),
({0,2,5,6},{2,4,5,6}),
({0,2,5,6},{0,1,3,4}),
({0,2,5,6},{0,2,3,4}),
({0,2,5,6},{1,2,3,4}),
({0,2,5,6},{0,3,4,6}),
({0,2,5,6},{1,3,4,6}),
({0,2,5,6},{2,3,4,6}),
({0,2,5,6},{3,4,5,6}),
({0,4,5,6},{0,1,2,6}),
({0,4,5,6},{0,1,5,6}),
({0,4,5,6},{0,2,5,6}),
({0,4,5,6},{1,2,5,6}),
({0,4,5,6},{0,4,5,6}),
({0,4,5,6},{1,4,5,6}),
({0,4,5,6},{2,4,5,6}),
({0,4,5,6},{0,1,2,3}),
({0,4,5,6},{0,1,3,6}),
({0,4,5,6},{0,2,3,6}),
({0,4,5,6},{1,2,3,6}),
({0,4,5,6},{0,3,5,6}),
({0,4,5,6},{1,3,5,6}),
({0,4,5,6},{2,3,5,6}),
({0,4,5,6},{3,4,5,6}),
({2,4,5,6},{0,1,2,6}),
({2,4,5,6},{0,1,5,6}),
({2,4,5,6},{0,2,5,6}),
({2,4,5,6},{1,2,5,6}),
({2,4,5,6},{0,4,5,6}),
({2,4,5,6},{1,4,5,6}),
({2,4,5,6},{2,4,5,6}),
({2,4,5,6},{0,1,2,3}),
({2,4,5,6},{0,1,3,6}),
({2,4,5,6},{0,2,3,6}),
({2,4,5,6},{1,2,3,6}),
({2,4,5,6},{0,3,5,6}),
({2,4,5,6},{1,3,5,6}),
({2,4,5,6},{2,3,5,6}),
({2,4,5,6},{3,4,5,6}),
({3,4,5,6},{0,1,2,6}),
({3,4,5,6},{0,1,5,6}),
({3,4,5,6},{0,2,5,6}),
({3,4,5,6},{1,2,5,6}),
({3,4,5,6},{0,4,5,6}),
({3,4,5,6},{1,4,5,6}),
({3,4,5,6},{2,4,5,6}),
({3,4,5,6},{3,4,5,6})]

theorem pal33_Z_complete : ∀ Z ∈ (univ : Finset C).powerset, Z.card = 4 → (1 : C) ∉ Z → Z ∈ pal33Zs := by decide
theorem pal33_T_complete : ∀ T ∈ (univ : Finset C).powerset, T.card = 4 → T ∈ pal33Ts := by decide
theorem pal33_z_29 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,3,4} T := by decide
theorem pal33_z_45 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,3,5} T := by decide
theorem pal33_z_53 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,4,5} T := by decide
theorem pal33_z_57 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,3,4,5} T := by decide
theorem pal33_z_60 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {2,3,4,5} T := by decide
theorem pal33_z_77 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,3,6} T := by decide
theorem pal33_z_85 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,4,6} T := by decide
theorem pal33_z_89 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,3,4,6} T := by decide
theorem pal33_z_92 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {2,3,4,6} T := by decide
theorem pal33_z_101 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,2,5,6} T := by decide
theorem pal33_z_105 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,3,5,6} T := by decide
theorem pal33_z_108 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {2,3,5,6} T := by decide
theorem pal33_z_113 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {0,4,5,6} T := by decide
theorem pal33_z_116 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {2,4,5,6} T := by decide
theorem pal33_z_120 : ∀ T ∈ pal33Ts, paletteCovered pal33Pairs {3,4,5,6} T := by decide

theorem pal33_covered (Z T : Finset C) (hz : Z.card + 3 = 7) (ht : T.card + 3 = 7)
    (hm : (1 : C) ∉ Z) (_ : false = true → Z = T) : paletteCovered pal33Pairs Z T := by
  have hZ := pal33_Z_complete Z (by simp) (by omega) hm
  have hT := pal33_T_complete T (by simp) (by omega)
  simp only [pal33Zs,List.mem_cons,List.not_mem_nil,or_false] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pal33_z_29 T hT
  · exact pal33_z_45 T hT
  · exact pal33_z_53 T hT
  · exact pal33_z_57 T hT
  · exact pal33_z_60 T hT
  · exact pal33_z_77 T hT
  · exact pal33_z_85 T hT
  · exact pal33_z_89 T hT
  · exact pal33_z_92 T hT
  · exact pal33_z_101 T hT
  · exact pal33_z_105 T hT
  · exact pal33_z_108 T hT
  · exact pal33_z_113 T hT
  · exact pal33_z_116 T hT
  · exact pal33_z_120 T hT
end Main7A2.NearOrbit
