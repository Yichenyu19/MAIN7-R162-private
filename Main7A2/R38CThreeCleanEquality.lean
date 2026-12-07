import Main7A2.R37CTerminalSlots
import Main7A2.AuditR61FiveStrictPositive
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r38c_three_clean_parameters (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3) :
    (clmzC G).card = 4 ∧ (ActualFiveReceivers G).card = 0 ∧ (degreeClass G 3).card = 4 := by
  have h := r36c_C5_terminal_closed G hc hS hC
  dsimp only at h
  rcases h with h | h
  · omega
  · exact h.2

/-- Every remaining vertex outside the C/clean/five block has
zero original charge. The three-clean branch exhausts the global budget. -/
theorem r38c_three_clean_other_zero (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3)
    {v : V} (hvC : v ∉ clmzC G) (hvZ : v ∉ ActualClean G) (hv5 : G.degree v ≠ 5) :
    clmzCharge G v = 0 := by
  classical
  obtain ⟨hk,hp,_⟩ := r38c_three_clean_parameters G hc hS hC hz
  let C := clmzC G
  let Z := ActualClean G
  let F := FiveVertices G
  let U := (C ∪ Z) ∪ F
  have h5 := r34c_all_C5 hc hS
  have hA := r34c_parent_empty G hc hS
  have hB := r34c_B_empty_of_C G hc hS hC
  have hother := C5_other_nonneg_of_four_R41 hc hA hB (fun _ hd => four_charge_nonneg hc hd)
  have hCZ : Disjoint C Z := by
    apply disjoint_left.mpr
    intro w hw hZ
    obtain ⟨x,s,hx,hs,e,f⟩ := h5 w hw
    have hm := (mem_lowHits G w x).2 ⟨e.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G w).Nonempty from ⟨x,hm⟩)
    have h0 := (mem_filter.mp hZ).2.2
    omega
  have hUF : Disjoint (C ∪ Z) F := by
    apply disjoint_left.mpr
    intro w hw hf
    have hd := (mem_filter.mp hf).2
    rcases mem_union.mp hw with hw | hw
    · have h7 := ((mem_clmzC G w).1 hw).1
      omega
    · have h7 := (mem_filter.mp hw).2.1
      omega
  have hblock := C5_clean_joint_charge hc h5 hA hB
  have hfive := aggregate_five_payment_all hc h5
  rw [hz,hk] at hblock
  rw [hk,hp] at hfive
  norm_num at hblock hfive
  have hU : (2:ℚ) ≤ ∑ w ∈ U, clmzCharge G w := by
    unfold U
    rw [sum_union hUF,sum_union hCZ]
    change (2:ℚ) ≤ (∑ w ∈ clmzC G, clmzCharge G w) + (∑ w ∈ ActualClean G, clmzCharge G w) + ∑ w ∈ FiveVertices G, clmzCharge G w
    linarith
  have hvU : v ∉ U := by
    simp only [U,C,Z,F,FiveVertices,mem_union,mem_filter,mem_univ,true_and]
    tauto
  have hle : (∑ w ∈ insert v U, clmzCharge G w) ≤ ∑ w, clmzCharge G w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hn
    apply hother w
    · intro h
      exact hn (mem_insert_of_mem (mem_union_left F (mem_union_left Z h)))
    · intro h
      exact hn (mem_insert_of_mem (mem_union_left F (mem_union_right C h)))
    · intro h
      exact hn (mem_insert_of_mem (mem_union_right (C ∪ Z) (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [sum_insert hvU] at hle
  have ht := pure_charge_total_le_two hS
  have hn := hother v hvC hvZ hv5
  linarith

/-- In the three-clean branch every five vertex must physically own
a C centre: R61 strict original charge cannot be lost in zero slack. -/
theorem r38c_three_clean_five_owner (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3)
    {v : V} (hv : G.degree v = 5) : (CNeighbours G v).Nonempty := by
  classical
  obtain ⟨hk,hp,_⟩ := r38c_three_clean_parameters G hc hS hC hz
  have hs := C5_equality_weighted_slack_zero hc (r34c_all_C5 hc hS)
    (r34c_parent_empty G hc hS) (r34c_B_empty_of_C G hc hS hC) hS
    (fun _ h => four_charge_nonneg hc h) (five_weighted_capacity_all hc) hz hk hp hv
  have hp0 : ActualFiveReceivers G = ∅ := card_eq_zero.mp hp
  have hpos := five_charge_strict_positive hc hv
  by_contra hn
  have hn0 : CNeighbours G v = ∅ := not_nonempty_iff_eq_empty.mp hn
  simp [WeightedFiveSlack,hn0,PNeighbours,hp0] at hs
  linarith

theorem r38c_three_clean_five_count (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3) :
    (FiveVertices G).card ≤ 4 := by
  classical
  have h := five_owner_incidence_sum (G := G) (clmzC G)
    (fun w hw => C5_unique_five_owner hc (r34c_all_C5 hc hS) hw)
  have hle := sum_le_sum (s := FiveVertices G) (fun v hv => show (1:ℚ) ≤ (((clmzC G).filter (G.Adj v)).card : ℚ) from by
    have hm := card_pos.mpr (r38c_three_clean_five_owner G hc hS hC hz (mem_filter.mp hv).2)
    change 0 < ((clmzC G).filter (G.Adj v)).card at hm
    exact_mod_cast hm)
  rw [h] at hle
  simp only [sum_const,nsmul_eq_mul,mul_one] at hle
  rw [(r38c_three_clean_parameters G hc hS hC hz).1] at hle
  exact_mod_cast hle

theorem r38c_three_clean_quartic_zero (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 3)
    {v : V} (hv : G.degree v = 4) : clmzCharge G v = 0 := by
  apply r38c_three_clean_other_zero G hc hS hC hz
  · intro h
    have h7 := ((mem_clmzC G v).1 h).1
    omega
  · intro h
    have h7 := (mem_filter.mp h).2.1
    omega
  · omega

end Main7A2
#print axioms Main7A2.r38c_three_clean_parameters
#print axioms Main7A2.r38c_three_clean_other_zero
#print axioms Main7A2.r38c_three_clean_five_owner
#print axioms Main7A2.r38c_three_clean_five_count
#print axioms Main7A2.r38c_three_clean_quartic_zero
