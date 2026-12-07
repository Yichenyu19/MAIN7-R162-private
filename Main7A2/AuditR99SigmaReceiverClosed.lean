import Main7A2.AuditR99HalfSigmaClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r99_sigma_ge_one (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    1 ≤ ∑ v ∈ FiveVertices G, clmzCharge G v := by
  rcases r99_sigma_levels hc hS with h | h | h <;> linarith

theorem r99_no_cubic_small_receivers (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hR : (R66Receivers G).card ≤ 1) :
    (degreeClass G 3).card = 0 := by
  classical
  by_contra hn
  obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have hv3 := (mem_degreeClass G v 3).1 hv
  have hvN : (G.neighborFinset v).Nonempty := by
    apply card_pos.mp
    rw [SimpleGraph.card_neighborFinset_eq_degree,hv3]
    omega
  obtain ⟨w,hw⟩ := hvN
  have e := (G.mem_neighborFinset v w).1 hw
  have hw7 := r68_cubic_neighbours_full hc hS hv3 e
  have hwL : w ∈ privateCubicSupports G := by
    apply mem_sdiff.mpr
    refine ⟨mem_filter.mpr ⟨(mem_degreeClass G w 7).2 hw7,?_⟩,?_⟩
    · rw [r35c_neighboursIn_card]
      have h := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj w)).Nonempty from
        ⟨v,mem_filter.mpr ⟨hv,e.symm⟩⟩)
      omega
    · rw [r67_C_empty_low_excess hc hS]
      simp
  have h := r76_private_cubic_two_receivers hc hS hwL
  rw [r35c_neighboursIn_card] at h
  have hcap := card_filter_le (R66Receivers G) (G.Adj w)
  omega

theorem r99_no_cubic_without_private_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hP : ActualFiveReceivers G = ∅) : (degreeClass G 3).card = 0 := by
  classical
  obtain ⟨x,hx⟩ := r51c_five_exists G hc hS
  have hZle := r43c_ordinary_five_clean_le_one G hc hS (mem_filter.mp hx).2
  by_cases hZ : (ActualClean G).card = 0
  · have hh := r68_ordinary_cubic_receiver_count hc hS
    rw [hZ,hP,card_empty] at hh
    omega
  have hz : (ActualClean G).card = 1 := by omega
  have hs := r99_sigma_ge_one hc hS
  have hb := r97_exact_ordinary_budget hc hS
  rw [hz] at hb
  norm_num at hb
  have hN : ((PrivateQuarticSupports G).card:ℚ) = 0 := by
    have hp : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
    linarith
  have he : PrivateQuarticSupports G = ∅ := card_eq_zero.mp (by exact_mod_cast hN)
  apply r99_no_cubic_small_receivers hc hS
  unfold R66Receivers
  rw [hP,he,union_empty,union_empty,hz]

theorem r99_no_cubic_single_private_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hZ : ActualClean G = ∅) (hN : PrivateQuarticSupports G = ∅)
    (hP : (ActualFiveReceivers G).card ≤ 1) : (degreeClass G 3).card = 0 := by
  apply r99_no_cubic_small_receivers hc hS
  unfold R66Receivers
  rw [hZ,hN,empty_union,union_empty]
  exact hP

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_sigma_ge_one
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_no_cubic_small_receivers
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_no_cubic_without_private_five
#print axioms Main7A2.AuditSpecial.MarkedBudget.r99_no_cubic_single_private_five
