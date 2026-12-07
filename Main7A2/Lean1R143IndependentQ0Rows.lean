import Main7A2.Lean1R143IndependentQ1Short
import Main7A2.Lean1R143ThreeOwnerBudgetComplete
import Main7A2.Lean1R143ThreeOwnerFiniteSets
import Main7A2.R60CSaturatedOwnerSplit

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
open ThreeOwnerArithmetic
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def ThreeOwnerSixRow (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Finset V :=
  (G.neighborFinset y).filter (fun v => G.degree v = 6)

theorem three_owner_private_inter (y : V) :
    fullNeighbours G y ∩ ActualFiveReceivers G = PNeighbours G y := by
  ext w
  constructor
  · intro hw
    exact mem_filter.mpr ⟨(mem_inter.mp hw).2,
      ((mem_fullNeighbours G y w).1 (mem_inter.mp hw).1).1⟩
  · intro hw
    obtain ⟨hp,e⟩ := mem_filter.mp hw
    have dw := (mem_filter.mp hp).2.1
    exact mem_inter.mpr ⟨(mem_fullNeighbours G y w).2 ⟨e,dw⟩,hp⟩

/-- A physical q=0 row with the exact R92 slot data. -/
def three_owner_q0_row (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3) {y : V} (dy : G.degree y = 5)
    (hiso : ∀ v, G.Adj y v → G.degree v ≠ 5) : Row 0 := by
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  have hf := five_full_count_ge_two_R41 hc dy
  have hp := card_le_card (r106_private_subset (G:=G) y)
  change (fullNeighbours G y).card + (ThreeOwnerSixRow G y).card = 5 at hpart
  refine
    { six := (ThreeOwnerSixRow G y).card
      priv := (PNeighbours G y).card
      dbl := (fullNeighbours G y).card - (PNeighbours G y).card
      slots := by omega
      six_le := by omega
      triple_six := ?_
      double_six := by omega }
  intro hsix
  have hf2 : (fullNeighbours G y).card = 2 := by omega
  have hP := five_two_full_two_receivers hc dy hf2 hn4
  omega

theorem three_owner_q0_score_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3) {y : V} (dy : G.degree y = 5)
    (hiso : ∀ v, G.Adj y v → G.degree v ≠ 5)
    (hm : (MidFiveSlots G y).card = 0) :
    ((three_owner_q0_row hc hS hA dy hiso).score:ℚ) = 6*clmzCharge G y := by
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hC := r67_C_empty_low_excess hc hS
  have hp := three_owner_good_mid_card hc hS hA dy
  rw [hm,add_zero] at hp
  have hi := five_weighted_capacity_identity_R42 hc dy hn4
  rw [r68_C_neighbours_empty hC y,card_empty,hm,hp] at hi
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  change (fullNeighbours G y).card + (ThreeOwnerSixRow G y).card = 5 at hpart
  have hq : ((fullNeighbours G y).card:ℚ) + (ThreeOwnerSixRow G y).card = 5 := by
    exact_mod_cast hpart
  change ((9 - 3*((ThreeOwnerSixRow G y).card:ℤ) + 3*((PNeighbours G y).card:ℤ) - (0:ℤ):ℤ):ℚ) = 6*clmzCharge G y
  push_cast
  norm_num
  linarith

theorem three_owner_pair_inter_eq (x y : V) :
    fullNeighbours G x ∩ fullNeighbours G y =
      (fullNeighbours G x).filter (G.Adj y) := by
  ext w
  simp only [mem_inter,mem_filter,mem_fullNeighbours]
  tauto

theorem three_owner_pair_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (dx : G.degree x = 5) (dy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (h : 0 < (ThreeOwnerSixRow G x).card ∨ 0 < (ThreeOwnerSixRow G y).card) :
    (fullNeighbours G x ∩ fullNeighbours G y).card ≤ 2 := by
  have oneSide (u v : V) (du : G.degree u = 5) (dv : G.degree v = 5)
      (hne : u ≠ v) (hi : ¬ G.Adj u v) (hs : 0 < (ThreeOwnerSixRow G u).card) :
      (fullNeighbours G u ∩ fullNeighbours G v).card ≤ 2 := by
    obtain ⟨s,hs⟩ := card_pos.mp hs
    have ds := (mem_filter.mp hs).2
    have eus := (G.mem_neighborFinset u s).1 (mem_filter.mp hs).1
    have hvs : v ≠ s := by intro e; rw [e,ds] at dv; omega
    rw [three_owner_pair_inter_eq]
    exact ProtectedRouting.three_high_common_bound hc hS eus du ds hne.symm hvs hi (by omega)
  rcases h with h | h
  · exact oneSide x y dx dy hxy hind h
  · rw [inter_comm]
    exact oneSide y x dy dx hxy.symm (fun e => hind e.symm) h

theorem three_owner_pair_strong_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (dx : G.degree x = 5) (dy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (h : 2 ≤ (ThreeOwnerSixRow G x).card ∨ 2 ≤ (ThreeOwnerSixRow G y).card) :
    (fullNeighbours G x ∩ fullNeighbours G y).card ≤ 1 := by
  rcases h with h | h
  · rw [three_owner_pair_inter_eq]
    exact Main7A2.Lean0R143.double_six_pair_common_full_card_le_one hc hS dx dy hxy hind h
  · rw [inter_comm,three_owner_pair_inter_eq]
    exact Main7A2.Lean0R143.double_six_pair_common_full_card_le_one hc hS dy dx hxy.symm
      (fun e => hind e.symm) h

/-- A common full support forces the two six rows disjoint as soon
as one of the owners has at least two six-neighbours. -/
theorem three_owner_marks_disjoint (hc : SevenCritical G)
    {x y : V} (dx : G.degree x = 5) (dy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (h : 2 ≤ (ThreeOwnerSixRow G x).card ∨ 2 ≤ (ThreeOwnerSixRow G y).card)
    (hcommon : 0 < (fullNeighbours G x ∩ fullNeighbours G y).card) :
    Disjoint (ThreeOwnerSixRow G x) (ThreeOwnerSixRow G y) := by
  classical
  have side (u v : V) (du : G.degree u = 5) (dv : G.degree v = 5)
      (hne : u ≠ v) (hi : ¬ G.Adj u v)
      (hu : 2 ≤ (ThreeOwnerSixRow G u).card)
      (hF : 0 < (fullNeighbours G u ∩ fullNeighbours G v).card) :
      Disjoint (ThreeOwnerSixRow G u) (ThreeOwnerSixRow G v) := by
    apply disjoint_left.mpr
    intro s hsu hsv
    obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({s}:Finset V).card < (ThreeOwnerSixRow G u).card by simp; omega)
    have hts : t ≠ s := fun e => htn (by simp [e])
    have ds := (mem_filter.mp hsu).2
    have dt := (mem_filter.mp ht).2
    have eus := (G.mem_neighborFinset u s).1 (mem_filter.mp hsu).1
    have evs := (G.mem_neighborFinset v s).1 (mem_filter.mp hsv).1
    have eut := (G.mem_neighborFinset u t).1 (mem_filter.mp ht).1
    have hd := Main7A2.r60c_two_six_disjoint_full hc du dv hne hi ds dt hts eus evs eut
    obtain ⟨w,hw⟩ := card_pos.mp hF
    exact disjoint_left.mp hd (mem_inter.mp hw).1 (mem_inter.mp hw).2
  rcases h with h | h
  · exact side x y dx dy hxy hind h hcommon
  · have h' : 0 < (fullNeighbours G y ∩ fullNeighbours G x).card := by rwa [inter_comm]
    exact (side y x dy dx hxy.symm (fun e => hind e.symm) h h').symm

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.three_owner_q0_score_exact
#print axioms Main7A2.Lean1R143.three_owner_pair_strong_cap
#print axioms Main7A2.Lean1R143.three_owner_marks_disjoint
