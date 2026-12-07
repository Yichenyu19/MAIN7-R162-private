import Main7A2.AuditC5ReceiverCompensation

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def ActualClean (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun w => G.degree w = 7 ∧ (lowHits G w).card = 0)

def ActualFiveReceivers (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (FiveReceiver G)

/-- All C centres are of type 3--5. Explicit structural premise. -/
def AllC5 (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ y ∈ clmzC G, ∃ x s : V, G.degree x = 3 ∧ G.degree s = 5 ∧
    G.Adj x y ∧ G.Adj y s

private theorem nin_card (A : Finset V) (v : V) :
    neighboursIn G A v = ((A.filter (G.Adj v)).card : ℤ) := by
  unfold neighboursIn
  rw [← sum_filter]
  simp

theorem actual_receiver_disjoint :
    Disjoint (ActualClean G) (ActualFiveReceivers G) := by
  classical
  apply disjoint_left.mpr
  intro w hZ hP
  obtain ⟨_,_,h0⟩ := mem_filter.mp hZ
  obtain ⟨_,_,z,_,h1⟩ := mem_filter.mp hP
  rw [h1,card_singleton] at h0
  omega

/-- Physical slots of a private five support: its actual owner is
not full and occupies one of its seven incident edges. -/
theorem private_five_full_slots {U : Finset V}
    (hU : ∀ u ∈ U, G.degree u = 7)
    {w : V} (hw : w ∈ ActualFiveReceivers G) :
    neighboursIn G U w ≤ 6 := by
  classical
  obtain ⟨_,hw7,z,hz5,hL⟩ := mem_filter.mp hw
  have hzL : z ∈ lowHits G w := by rw [hL]; simp
  have ez := ((mem_lowHits G w z).1 hzL).1
  have hsub : U.filter (G.Adj w) ⊆ (G.neighborFinset w).erase z := by
    intro u hu
    obtain ⟨huU,eu⟩ := mem_filter.mp hu
    refine mem_erase.mpr ⟨?_,(G.mem_neighborFinset w u).2 eu⟩
    intro h
    subst u
    have h7 := hU z huU
    omega
  have h := card_le_card hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset w z).2 ez),
    SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
  rw [nin_card]
  omega

theorem C5_actual_receivers_ge_three (hc : SevenCritical G)
    (h5 : AllC5 G) {y : V} (hy : y ∈ clmzC G) :
    3 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y := by
  classical
  obtain ⟨x,s,hx,hs,e,f⟩ := h5 y hy
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hne : s ≠ x := by intro h; rw [h,hx] at hs; omega
  obtain ⟨D,hD,hdata⟩ := C5_three_real_receivers hc e hx hy7 hs hne f
  have hsub : D ⊆ (ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨ew,hw7,hR⟩ := hdata w hw
    refine mem_filter.mpr ⟨?_,ew⟩
    rcases hR with hL | hP
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw7,hL⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hP⟩)
  have h := card_le_card hsub
  rw [nin_card]
  omega

theorem C5_actual_clean_ge_two (hc : SevenCritical G)
    (h5 : AllC5 G) {y : V} (hy : y ∈ clmzC G) :
    2 ≤ neighboursIn G (ActualClean G) y := by
  classical
  obtain ⟨x,s,hx,hs,e,f⟩ := h5 y hy
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hne : s ≠ x := by intro h; rw [h,hx] at hs; omega
  obtain ⟨D,hD,hdata⟩ := C5_two_clean_donors hc e hx hy7 hs hne f
  have hsub : D ⊆ (ActualClean G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨ew,hw7,hL⟩ := hdata w hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,hL⟩,ew⟩
  have h := card_le_card hsub
  rw [nin_card]
  omega

/-- Joint slots reserved by C5 and a disjoint set L of private cubic
supports. All slots refer to the same graph; one cannot charge the
nonclean receiver as if it were a clean donor. -/
theorem C5_joint_receiver_budget (hc : SevenCritical G) (h5 : AllC5 G)
    (L : Finset V) (hCL : Disjoint (clmzC G) L)
    (hL7 : ∀ y ∈ L, G.degree y = 7)
    (hLrecv : ∀ y ∈ L, 1 ≤ neighboursIn G
      (ActualClean G ∪ ActualFiveReceivers G) y) :
    3 * ((clmzC G).card : ℤ) + (L.card : ℤ) ≤
      7 * ((ActualClean G).card : ℤ) + 6 * ((ActualFiveReceivers G).card : ℤ) := by
  classical
  let C := clmzC G
  let Z := ActualClean G
  let P := ActualFiveReceivers G
  let R := Z ∪ P
  let U := C ∪ L
  have hU (u : V) (hu : u ∈ U) : G.degree u = 7 := by
    rcases mem_union.mp hu with h | h
    · exact ((mem_clmzC G u).1 h).1
    · exact hL7 u h
  have hC : 3 * (C.card : ℤ) ≤ edgesBetween G C R := by
    unfold edgesBetween
    have h := sum_le_sum (s := C) (fun y hy => C5_actual_receivers_ge_three hc h5 hy)
    simpa [R,Z,P,mul_comm] using h
  have hL : (L.card : ℤ) ≤ edgesBetween G L R := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun y hy => hLrecv y hy)
    simpa [R,Z,P] using h
  have hleft : edgesBetween G U R = edgesBetween G C R + edgesBetween G L R := by
    unfold edgesBetween U
    exact sum_union hCL
  have hZ : edgesBetween G Z U ≤ 7 * (Z.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7 : ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : U.filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [nin_card]
        omega
      _ = _ := by simp [mul_comm]
  have hP : edgesBetween G P U ≤ 6 * (P.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ P, (6 : ℤ) :=
        sum_le_sum (fun w hw => private_five_full_slots (fun u hu => hU u hu) hw)
      _ = _ := by simp [mul_comm]
  have hright : edgesBetween G R U = edgesBetween G Z U + edgesBetween G P U := by
    unfold edgesBetween R
    exact sum_union actual_receiver_disjoint
  have he := edgesBetween_comm G U R
  change 3 * (C.card : ℤ) + (L.card : ℤ) ≤ 7 * (Z.card : ℤ) + 6 * (P.card : ℤ)
  omega

/-- The clean-only incidence lower bound is kept separately; it is
not replaced by the joint receiver bound. -/
theorem C5_clean_slot_budget (hc : SevenCritical G) (h5 : AllC5 G) :
    2 * ((clmzC G).card : ℤ) ≤ 7 * ((ActualClean G).card : ℤ) := by
  classical
  let C := clmzC G
  let Z := ActualClean G
  have hC : 2 * (C.card : ℤ) ≤ edgesBetween G C Z := by
    unfold edgesBetween
    have h := sum_le_sum (s := C) (fun y hy => C5_actual_clean_ge_two hc h5 hy)
    simpa [Z,mul_comm] using h
  have hZ : edgesBetween G Z C ≤ 7 * (Z.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7 : ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : C.filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [nin_card]
        omega
      _ = _ := by simp [mul_comm]
  have he := edgesBetween_comm G C Z
  change 2 * (C.card : ℤ) ≤ 7 * (Z.card : ℤ)
  omega

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.actual_receiver_disjoint
#print axioms Main7A2.AuditSpecial.private_five_full_slots
#print axioms Main7A2.AuditSpecial.C5_actual_receivers_ge_three
#print axioms Main7A2.AuditSpecial.C5_actual_clean_ge_two
#print axioms Main7A2.AuditSpecial.C5_joint_receiver_budget
#print axioms Main7A2.AuditSpecial.C5_clean_slot_budget
