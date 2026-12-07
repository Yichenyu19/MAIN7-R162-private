import Main7A2.R43COrdinaryFiveMargin
import Main7A2.AuditPureCubicReceivers
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Pure cubic / six / seven is now an unconditional closed branch
of the low-excess reduction. No external private-support premise. -/
theorem r43c_ordinary_requires_four_or_five (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (degreeClass G 4).Nonempty ∨ (FiveVertices G).Nonempty := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨_,hB,_,hmin,_⟩ := r43c_ordinary_gateway G hc hS
  have hd (v : V) : G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7 := by
    have hlo := hmin v
    have hhi := hc.max_degree_le v
    have h4 : G.degree v ≠ 4 := by
      intro h
      have hm : v ∈ degreeClass G 4 := (mem_degreeClass G v 4).2 h
      rw [hn.1] at hm
      simp at hm
    have h5 : G.degree v ≠ 5 := by
      intro h
      have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hn.2] at hm
      simp at hm
    omega
  exact AuditReceiver.pure_cubic_domain_impossible hc hd hS
    (r35c_cubic_full_of_no_B G hc hB) (r35c_private_cubic_incidence G hc hS)

/-- Integer budget for the five population. The stronger independent
owner bound is recovered by charging each five one quarter. -/
theorem r43c_ordinary_five_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    6*(ActualClean G).card + (FiveVertices G).card ≤ 12 := by
  classical
  have h := r43c_ordinary_joint_budget G hc hS
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v hv => four_charge_nonneg hc ((mem_degreeClass G v 4).1 hv))
  have h5 := sum_le_sum (s := FiveVertices G) (fun y hy =>
    r43c_ordinary_five_sixth hc hS (mem_filter.mp hy).2)
  simp only [sum_const,nsmul_eq_mul] at h5
  have hq : 6*((ActualClean G).card:ℚ) + (FiveVertices G).card ≤ 12 := by linarith
  exact_mod_cast hq

theorem r43c_ordinary_independent_five_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    4*(ActualClean G).card + (FiveVertices G).card ≤ 8 := by
  classical
  have h := r43c_ordinary_joint_budget G hc hS
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v hv => four_charge_nonneg hc ((mem_degreeClass G v 4).1 hv))
  have h5 := sum_le_sum (s := FiveVertices G) (fun y hy =>
    r43c_ordinary_five_quarter hc hS (mem_filter.mp hy).2
      (fun v e hv => hind y v (mem_filter.mp hy).2 hv e))
  simp only [sum_const,nsmul_eq_mul] at h5
  have hq : 4*((ActualClean G).card:ℚ) + (FiveVertices G).card ≤ 8 := by linarith
  exact_mod_cast hq

theorem r43c_ordinary_private_five_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    2*(ActualClean G).card + (ActualFiveReceivers G).card ≤ 4 := by
  classical
  have h := r43c_ordinary_joint_budget G hc hS
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v hv => four_charge_nonneg hc ((mem_degreeClass G v 4).1 hv))
  have h5 := aggregate_five_payment_all hc (all_C5_low_excess hc hS)
  have hC := r67_C_empty_low_excess hc hS
  rw [hC,card_empty] at h5
  change (0:ℚ)/8 + ((ActualFiveReceivers G).card:ℚ)/2 ≤
    ∑ v ∈ FiveVertices G, clmzCharge G v at h5
  have hq : 2*((ActualClean G).card:ℚ) + (ActualFiveReceivers G).card ≤ 4 := by linarith
  exact_mod_cast hq

theorem r43c_ordinary_cubic_receiver_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    3*(degreeClass G 3).card ≤ 7*(ActualClean G).card + 6*(ActualFiveReceivers G).card := by
  classical
  obtain ⟨_,hB,hC,_,_⟩ := r43c_ordinary_gateway G hc hS
  let L := privateCubicSupports G
  have hCL : Disjoint (clmzC G) L := by rw [hC]; simp
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have h := C5_joint_receiver_budget hc (all_C5_low_excess hc hS) L hCL hL7
    (fun _ hy => r35c_private_cubic_receiver G hc hy)
  have hcL := r35c_private_cubic_slots G hc hS hB
  change L.card + (clmzC G).card = 3*(degreeClass G 3).card at hcL
  rw [hC,card_empty] at h hcL
  omega

theorem r43c_ordinary_cubic_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    3*(degreeClass G 3).card + 5*(ActualClean G).card ≤ 24 := by
  have h1 := r43c_ordinary_private_five_budget G hc hS
  have h2 := r43c_ordinary_cubic_receiver_budget G hc hS
  omega

/-- Without fives there are no private-five receivers and the
remaining branch necessarily contains quartics. -/
theorem r43c_no_five_terminal (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) :
    (degreeClass G 4).Nonempty ∧ (degreeClass G 3).card ≤ 4 ∧
      3*(degreeClass G 3).card ≤ 7*(ActualClean G).card := by
  classical
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,y,hy,_⟩ := mem_filter.mp hw
    have hm : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
    rw [hF] at hm
    simp at hm
  have h := r43c_ordinary_cubic_receiver_budget G hc hS
  rw [hP,card_empty] at h
  have hz := r43c_ordinary_clean_le_two G hc hS
  have h45 := r43c_ordinary_requires_four_or_five G hc hS
  rw [hF] at h45
  simp only [Finset.not_nonempty_empty,or_false] at h45
  exact ⟨h45,by omega,by omega⟩

end Main7A2
#print axioms Main7A2.r43c_ordinary_requires_four_or_five
#print axioms Main7A2.r43c_ordinary_five_count
#print axioms Main7A2.r43c_ordinary_independent_five_count
#print axioms Main7A2.r43c_ordinary_private_five_budget
#print axioms Main7A2.r43c_ordinary_cubic_receiver_budget
#print axioms Main7A2.r43c_ordinary_cubic_count
#print axioms Main7A2.r43c_no_five_terminal
