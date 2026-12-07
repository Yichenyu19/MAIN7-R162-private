import Main7A2.NearOrbitPaletteCover
import Main7A2.NearOrbitCertData52
open Main7 Finset
namespace Main7A2.NearOrbit
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def r22cPal52Zs : List (Finset C) := [{0,2},{0,3},{2,3},{0,4},{2,4},{3,4},{0,5},{2,5},{3,5},{4,5},{0,6},{2,6},{3,6},{4,6},{5,6}]
def r22cPal52Ts : List (Finset C) := [{0,1,2,3,4},{0,1,2,3,5},{0,1,2,4,5},{0,1,3,4,5},{0,2,3,4,5},{1,2,3,4,5},{0,1,2,3,6},{0,1,2,4,6},{0,1,3,4,6},{0,2,3,4,6},{1,2,3,4,6},{0,1,2,5,6},{0,1,3,5,6},{0,2,3,5,6},{1,2,3,5,6},{0,1,4,5,6},{0,2,4,5,6},{1,2,4,5,6},{0,3,4,5,6},{1,3,4,5,6},{2,3,4,5,6}]
def r22cPal52Pairs : List PalettePair := [({0,2},{0,1,2,5,6}),
({0,2},{0,1,4,5,6}),
({0,2},{0,2,4,5,6}),
({0,2},{1,2,4,5,6}),
({0,2},{0,3,4,5,6}),
({0,2},{1,3,4,5,6}),
({0,2},{2,3,4,5,6}),
({0,6},{0,1,2,5,6}),
({0,6},{0,1,2,4,5}),
({0,6},{0,1,4,5,6}),
({0,6},{0,2,4,5,6}),
({0,6},{1,2,4,5,6}),
({0,6},{0,1,3,4,5}),
({0,6},{0,2,3,4,5}),
({0,6},{1,2,3,4,5}),
({0,6},{0,3,4,5,6}),
({0,6},{1,3,4,5,6}),
({0,6},{2,3,4,5,6}),
({2,6},{0,1,2,5,6}),
({2,6},{0,1,2,4,5}),
({2,6},{0,1,4,5,6}),
({2,6},{0,2,4,5,6}),
({2,6},{1,2,4,5,6}),
({2,6},{0,1,3,4,5}),
({2,6},{0,2,3,4,5}),
({2,6},{1,2,3,4,5}),
({2,6},{0,3,4,5,6}),
({2,6},{1,3,4,5,6}),
({2,6},{2,3,4,5,6}),
({5,6},{0,1,2,5,6}),
({5,6},{0,1,2,4,6}),
({5,6},{0,1,4,5,6}),
({5,6},{0,2,4,5,6}),
({5,6},{1,2,4,5,6}),
({5,6},{0,1,2,3,4}),
({5,6},{0,1,3,4,6}),
({5,6},{0,2,3,4,6}),
({5,6},{1,2,3,4,6}),
({5,6},{0,3,4,5,6}),
({5,6},{1,3,4,5,6}),
({5,6},{2,3,4,5,6})]

theorem r22c_pal52_Z_complete : ∀ Z ∈ (univ : Finset C).powerset, Z.card = 2 → (1 : C) ∉ Z → Z ∈ r22cPal52Zs := by decide
theorem r22c_pal52_T_complete : ∀ T ∈ (univ : Finset C).powerset, T.card = 5 → T ∈ r22cPal52Ts := by decide
theorem r22c_pal52_z_5 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {0,2} T := by decide
theorem r22c_pal52_z_9 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {0,3} T := by decide
theorem r22c_pal52_z_12 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {2,3} T := by decide
theorem r22c_pal52_z_17 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {0,4} T := by decide
theorem r22c_pal52_z_20 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {2,4} T := by decide
theorem r22c_pal52_z_24 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {3,4} T := by decide
theorem r22c_pal52_z_33 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {0,5} T := by decide
theorem r22c_pal52_z_36 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {2,5} T := by decide
theorem r22c_pal52_z_40 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {3,5} T := by decide
theorem r22c_pal52_z_48 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {4,5} T := by decide
theorem r22c_pal52_z_65 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {0,6} T := by decide
theorem r22c_pal52_z_68 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {2,6} T := by decide
theorem r22c_pal52_z_72 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {3,6} T := by decide
theorem r22c_pal52_z_80 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {4,6} T := by decide
theorem r22c_pal52_z_96 : ∀ T ∈ r22cPal52Ts, paletteCovered r22cPal52Pairs {5,6} T := by decide

theorem r22c_pal52_covered (Z T : Finset C) (hz : Z.card + 5 = 7) (ht : T.card + 2 = 7) (hm : (1 : C) ∉ Z) (_ : false = true → Z = T) : paletteCovered r22cPal52Pairs Z T := by
  have hZ := r22c_pal52_Z_complete Z (by simp) (by omega) hm
  have hT := r22c_pal52_T_complete T (by simp) (by omega)
  simp only [r22cPal52Zs,List.mem_cons,List.not_mem_nil,or_false] at hZ
  rcases hZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r22c_pal52_z_5 T hT
  · exact r22c_pal52_z_9 T hT
  · exact r22c_pal52_z_12 T hT
  · exact r22c_pal52_z_17 T hT
  · exact r22c_pal52_z_20 T hT
  · exact r22c_pal52_z_24 T hT
  · exact r22c_pal52_z_33 T hT
  · exact r22c_pal52_z_36 T hT
  · exact r22c_pal52_z_40 T hT
  · exact r22c_pal52_z_48 T hT
  · exact r22c_pal52_z_65 T hT
  · exact r22c_pal52_z_68 T hT
  · exact r22c_pal52_z_72 T hT
  · exact r22c_pal52_z_80 T hT
  · exact r22c_pal52_z_96 T hT
end Main7A2.NearOrbit
#print axioms Main7A2.NearOrbit.r22c_pal52_covered
