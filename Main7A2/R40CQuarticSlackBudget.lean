import Main7A2.R40CDeficientCubicBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Do not discard quartic charges when deriving the two-clean
weighted slack budget. The quartic and five blocks compete for
the very same gap. -/
theorem r40c_joint_quartic_five_slack (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    (∑ v ∈ degreeClass G 4, clmzCharge G v) +
      (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤
      ((clmzC G).card : ℚ)/4 - ((ActualFiveReceivers G).card : ℚ)/2 := by
  classical
  let C := clmzC G
  let Z := ActualClean G
  let F := FiveVertices G
  let Q := degreeClass G 4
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
  have hUQ : Disjoint U Q := by
    apply disjoint_left.mpr
    intro v hv hq
    have h4 := (mem_degreeClass G v 4).1 hq
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hv with hv | hv
      · have h7 := ((mem_clmzC G v).1 hv).1
        omega
      · have h7 := (mem_filter.mp hv).2.1
        omega
    · have h5 := (mem_filter.mp hv).2
      omega
  have hle : (∑ w ∈ U ∪ Q, clmzCharge G w) ≤ ∑ w, clmzCharge G w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hn
    apply hother w
    · intro h
      exact hn (mem_union_left Q (mem_union_left F (mem_union_left Z h)))
    · intro h
      exact hn (mem_union_left Q (mem_union_left F (mem_union_right C h)))
    · intro h
      exact hn (mem_union_left Q (mem_union_right (C ∪ Z) (mem_filter.mpr ⟨mem_univ _,h⟩)))
  rw [sum_union hUQ] at hle
  unfold U at hle
  rw [sum_union hUF,sum_union hCZ] at hle
  have hblock := C5_clean_joint_charge hc h5 hA hB
  rw [hz] at hblock
  have hslack := weighted_five_slack_sum hc h5
  have ht := pure_charge_total_le_two hS
  change (∑ w ∈ clmzC G, clmzCharge G w) + (∑ w ∈ ActualClean G, clmzCharge G w) +
      (∑ w ∈ FiveVertices G, clmzCharge G w) + (∑ w ∈ degreeClass G 4, clmzCharge G w) ≤
      ∑ w, clmzCharge G w at hle
  linarith

theorem r40c_quartic_charge_le_gap (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) {v : V} (hv : G.degree v = 4) :
    clmzCharge G v ≤ ((clmzC G).card : ℚ)/4 - ((ActualFiveReceivers G).card : ℚ)/2 := by
  classical
  have hb := r40c_joint_quartic_five_slack G hc hS hC hz
  have hs := single_le_sum (f := clmzCharge G)
    (fun w hw => four_charge_nonneg hc ((mem_degreeClass G w 4).1 hw))
    ((mem_degreeClass G v 4).2 hv)
  have hf : 0 ≤ ∑ w ∈ FiveVertices G, WeightedFiveSlack G w :=
    sum_nonneg (fun w hw => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hw)
  linarith

end Main7A2
#print axioms Main7A2.r40c_joint_quartic_five_slack
#print axioms Main7A2.r40c_quartic_charge_le_gap
