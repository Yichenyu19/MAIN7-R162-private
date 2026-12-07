import Main7A2.AuditR68OrdinaryExtraSlack
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r68_ordinary_cubic_receiver_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    3*(degreeClass G 3).card ≤ 7*(ActualClean G).card + 6*(ActualFiveReceivers G).card := by
  classical
  let L := privateCubicSupports G
  have hC := r67_C_empty_low_excess hc hS
  have hCL : Disjoint (clmzC G) L := by rw [hC]; simp
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have h := C5_joint_receiver_budget hc (all_C5_low_excess hc hS) L hCL hL7
    (fun _ hy => r35c_private_cubic_receiver G hc hy)
  have hcL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  change L.card + (clmzC G).card = 3*(degreeClass G 3).card at hcL
  rw [hC,card_empty] at h hcL
  omega

/-- The cubic population, clean receivers, and five owners with
nonzero extra slack compete for a single finite integer budget. -/
theorem r68_coupled_cubic_five_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    3*(degreeClass G 3).card + 5*(ActualClean G).card +
      2*(OrdinaryFiveExtra G).card ≤ 24 := by
  have h1 := r68_joint_receiver_slack_budget hc hS
  have h2 := r68_ordinary_cubic_receiver_count hc hS
  omega

/-- For independent fives the extra-slack cost is three rather
than two in the same cubic budget. -/
theorem r68_joint_independent_receiver_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    4*(ActualClean G).card + 2*(ActualFiveReceivers G).card +
      (OrdinaryFiveExtra G).card ≤ 8 := by
  classical
  have hC := r67_C_empty_low_excess hc hS
  have hb := C5_weighted_slack_budget hc (all_C5_low_excess hc hS)
    (no_parents_low_excess hc hS) (no_B_at_low_excess hc hS) hS
    (fun _ hv => four_charge_nonneg hc hv)
  rw [hC,card_empty] at hb
  have hsub : OrdinaryFiveExtra G ⊆ FiveVertices G := filter_subset _ _
  have hsum := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
    (fun v hv _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv)
  have hmargin : (∑ v ∈ OrdinaryFiveExtra G, (1/4:ℚ)) ≤
      ∑ v ∈ OrdinaryFiveExtra G, WeightedFiveSlack G v := by
    apply sum_le_sum
    intro v hv
    obtain ⟨hvF,hf⟩ := mem_filter.mp hv
    have h5 := (mem_filter.mp hvF).2
    exact r68_non_two_full_independent_slack hc hC h5 hf (fun w e hw => hind v w h5 hw e)
  simp only [sum_const,nsmul_eq_mul] at hmargin
  have hq : 4*((ActualClean G).card:ℚ) + 2*(ActualFiveReceivers G).card +
      (OrdinaryFiveExtra G).card ≤ 8 := by norm_num at hb; linarith
  exact_mod_cast hq

theorem r68_coupled_cubic_independent_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    3*(degreeClass G 3).card + 5*(ActualClean G).card +
      3*(OrdinaryFiveExtra G).card ≤ 24 := by
  have h1 := r68_joint_independent_receiver_budget hc hS hind
  have h2 := r68_ordinary_cubic_receiver_count hc hS
  omega

theorem r68_eight_cubic_terminal (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : (degreeClass G 3).card = 8) :
    (ActualClean G).card = 0 ∧ (ActualFiveReceivers G).card = 4 ∧
      OrdinaryFiveExtra G = ∅ := by
  have h := r68_coupled_cubic_five_budget hc hS
  have h1 := r68_joint_receiver_slack_budget hc hS
  have h2 := r68_ordinary_cubic_receiver_count hc hS
  exact ⟨by omega,by omega,card_eq_zero.mp (by omega)⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r68_ordinary_cubic_receiver_count
#print axioms Main7A2.AuditSpecial.r68_coupled_cubic_five_budget
#print axioms Main7A2.AuditSpecial.r68_joint_independent_receiver_budget
#print axioms Main7A2.AuditSpecial.r68_coupled_cubic_independent_budget
#print axioms Main7A2.AuditSpecial.r68_eight_cubic_terminal
