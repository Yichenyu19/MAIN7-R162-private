import Main7A2.AuditR67CSixVacancyLock
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With a retained C stem, the missing colour of a common six
leaf is exactly the unique exterior colour present at its cubic end. -/
theorem r67_C_six_unique_outside (hc : SevenCritical G)
    (hz2 : (ActualClean G).card = 2)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hz : G.degree z = 3) (ezw : G.Adj z w)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∈ commonPresent φ)
    {q : Fin 7} (hsq : φ.Missing s q) :
    q ∉ commonPresent φ ∧ ¬ φ.Missing z q ∧
      ∀ m, m ∉ commonPresent φ → m ≠ q → φ.Missing z m := by
  classical
  have hq := r67_C_six_missing_outside hc hz2 e hx hy hwC hz ezw hs φ f l hf hl hsq
  have hzq : ¬ φ.Missing z q := fun h => r67_C_six_no_shared_outside hc hz2 e hx hy hwC hz ezw
    hs hsx φ f l hf hl hq h hsq
  refine ⟨hq,hzq,?_⟩
  intro m hm hmq
  by_contra hzm
  let A := φ.retainedMissing univ z
  have hzx : z ≠ x := by intro h; rw [h,hx] at hz; omega
  have hzy : z ≠ y := by intro h; rw [h,hy] at hz; omega
  have hA := φ.degree_add_fanMissing e z
  simp only [hz,hzx,hzy,or_self,ite_false,Nat.add_zero] at hA
  have hR := commonPresent_card hc e φ
  rw [hx,hy] at hR
  have hsub : (commonPresent φ ∪ ({q,m} : Finset (Fin 7))) ⊆ univ \ A := by
    intro c h
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro hmiss
    have hv := (mem_filter.mp hmiss).2
    rcases mem_union.mp h with h | h
    · exact r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf c h hv
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hzq hv
      · exact hzm hv
  have hd : Disjoint (commonPresent φ) ({q,m} : Finset (Fin 7)) := by
    apply disjoint_left.mpr
    intro c h hc'
    simp only [mem_insert,mem_singleton] at hc'
    rcases hc' with rfl | rfl
    · exact hq h
    · exact hm h
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_pair hmq.symm,card_sdiff_of_subset (subset_univ _),
    card_univ,Fintype.card_fin] at h
  change 3 + A.card = 7 at hA
  omega

/-- A local physical package: the two triangular routes of a
retained C at a five owner, together with a common six stem. -/
structure CTriangleSix (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y w z s u v : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  dw : w ∈ clmzC G
  dz : G.degree z = 3
  ds : G.degree s = 6
  du : G.degree u = 7
  dv : G.degree v = 7
  sx : s ≠ x
  uv : u ≠ v
  stem : (FanRoot G x y).Adj y w
  sixStem : (FanRoot G x y).Adj y s
  leg : (FanRoot G x y).Adj w z
  sideU : (FanRoot G x y).Adj w u
  legU : (FanRoot G x y).Adj u z
  sideV : (FanRoot G x y).Adj w v
  legV : (FanRoot G x y).Adj v z

namespace CTriangleSix
variable {x y w z s u v : V} (T : CTriangleSix G x y w z s u v)
include T

def flip : CTriangleSix G x y w z s v u :=
  ⟨T.edge,T.dx,T.dy,T.dw,T.dz,T.ds,T.dv,T.du,T.sx,T.uv.symm,
    T.stem,T.sixStem,T.leg,T.sideV,T.legV,T.sideU,T.legU⟩

theorem dw7 : G.degree w = 7 := ((mem_clmzC G w).1 T.dw).1

theorem zx : z ≠ x := by intro h; have hd := T.dz; rw [h,T.dx] at hd; omega
theorem zy : z ≠ y := by intro h; have hd := T.dz; rw [h,T.dy] at hd; omega
theorem zs : z ≠ s := by intro h; have hd := T.dz; rw [h,T.ds] at hd; omega

theorem ezw : G.Adj z w := (fanRoot_adj_iff.mp T.leg).1.symm

theorem unique_outside (hc : SevenCritical G) (hz2 : (ActualClean G).card = 2)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) :
    q ∉ commonPresent φ ∧ ¬ φ.Missing z q ∧
      ∀ m, m ∉ commonPresent φ → m ≠ q → φ.Missing z m :=
  r67_C_six_unique_outside hc hz2 T.edge T.dx T.dy T.dw T.dz T.ezw T.ds T.sx φ T.stem T.sixStem hf hl hq

theorem leg_common (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ) :
    φ.colour T.leg ∈ commonPresent φ := by
  have hxw : x ≠ w := by intro h; have hd := T.dx; rw [h,T.dw7] at hd; omega
  exact five_six_strong_arm_common hc T.edge T.dx T.dy hxw T.zx.symm T.zy.symm
    (by have h := T.dz; omega) φ T.stem T.leg hf

theorem leg_ne_six_of_missing_y (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    {q : Fin 7} (hq : φ.Missing s q) (hyq : φ.Missing y q) :
    φ.colour T.leg ≠ φ.colour T.sixStem := by
  intro h
  have hxw : x ≠ w := by intro h; have hd := T.dx; rw [h,T.dw7] at hd; omega
  have hlink := five_six_strong_leg_link_y hc T.edge T.dx T.dy hxw T.zx.symm T.zy.symm
    (by have h := T.dz; omega) φ T.stem T.leg hf hyq
  rw [h] at hlink
  exact single_edge_component_separate φ T.sixStem hyq hq T.zy T.zs hlink

/-- If the outside leg is at u, the other common colour is on
w-u. This is forced by the genuine double-deletion projection. -/
theorem sideU_eq_six (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hf : φ.colour T.stem ∉ commonPresent φ)
    (hl : φ.colour T.sixStem ∈ commonPresent φ)
    (hb : φ.colour T.leg ≠ φ.colour T.sixStem)
    (hU : φ.colour T.legU ∉ commonPresent φ) :
    φ.colour T.sideU = φ.colour T.sixStem := by
  classical
  have hleg := T.leg_common hc φ hf
  have hcard := commonPresent_card hc T.edge φ
  rw [T.dx,T.dy] at hcard
  have hpal : commonPresent φ = {φ.colour T.leg,φ.colour T.sixStem} := by
    symm
    apply eq_of_subset_of_card_le
    · intro c h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl <;> assumption
    · rw [card_pair hb]; omega
  by_contra hn
  have hside : φ.colour T.sideU ∉ commonPresent φ := by
    rw [hpal]
    simp only [mem_insert,mem_singleton]
    rintro (h | h)
    · exact φ.proper T.sideU T.leg T.legU.ne h
    · exact hn h
  exact r66_retained_cubic_triangle_forbidden hc T.edge T.dx T.dy T.dw7 T.du T.dz φ
    T.stem T.leg T.sideU T.legU hf hside hU

end CTriangleSix
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r67_C_six_unique_outside
#print axioms Main7A2.AuditSpecial.CTriangleSix.leg_common
#print axioms Main7A2.AuditSpecial.CTriangleSix.leg_ne_six_of_missing_y
#print axioms Main7A2.AuditSpecial.CTriangleSix.sideU_eq_six
