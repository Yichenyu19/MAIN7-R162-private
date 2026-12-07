import Main7A2.R51CMixedQuarticGateway
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The paper's two small excesses reduce to the sole case S=2. -/
theorem r51c_excess_two (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    defectSum G = 2 := by
  classical
  obtain ⟨y,hy⟩ := r51c_five_exists G hc hS
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hp := five_charge_strict_positive hc (mem_filter.mp hy).2
  have hle := single_le_sum (f := clmzCharge G) (fun v _ => hn v) (mem_univ y)
  rw [clmzCharge_total] at hle
  have hpos : (0:ℚ) < 2 * (G.edgeFinset.card:ℚ) - 6 * (Fintype.card V:ℚ) := by linarith
  have hpos' : (0:ℤ) < 2 * (G.edgeFinset.card:ℤ) - 6 * (Fintype.card V:ℤ) := by exact_mod_cast hpos
  have he := defectSum_eq G
  unfold edgeCount vertexCount at he
  obtain ⟨t,ht⟩ := defectSum_even G
  omega

theorem r51c_full_degree_count (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (degreeClass G 7).card =
      3*(degreeClass G 3).card + 2*(degreeClass G 4).card + (FiveVertices G).card + 2 := by
  classical
  have hmin := (r43c_ordinary_gateway G hc hS).2.2.2.1
  have hpoint (v : V) : (G.degree v:ℤ) - 6 =
    (if G.degree v = 7 then (1:ℤ) else 0) -
    3*(if G.degree v = 3 then (1:ℤ) else 0) -
    2*(if G.degree v = 4 then (1:ℤ) else 0) -
    (if G.degree v = 5 then (1:ℤ) else 0) := by
    have hlo := hmin v
    have hhi := hc.max_degree_le v
    interval_cases h : G.degree v <;> simp [h] at *
  have he := r51c_excess_two G hc hS
  unfold defectSum at he
  simp_rw [hpoint] at he
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at he
  simp only [← sum_filter] at he
  simp at he
  change ((degreeClass G 7).card:ℤ) - 3*((degreeClass G 3).card:ℤ) -
    2*((degreeClass G 4).card:ℤ) - ((FiveVertices G).card:ℤ) = 2 at he
  omega

/-- Minimum-degree-five branch, exact full count and even-order
reduction. This does not assert the still open matching dichotomy. -/
theorem r51c_min_five_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    (degreeClass G 7).card = (FiveVertices G).card + 2 ∧
    (ActualClean G).card ≤ 1 ∧ (FiveVertices G).Nonempty := by
  have h3 : degreeClass G 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hd := (mem_degreeClass G v 3).1 hv
    have hh := hmin v
    omega
  have h4 : degreeClass G 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hd := (mem_degreeClass G v 4).1 hv
    have hh := hmin v
    omega
  have h := r51c_full_degree_count G hc hS
  rw [h3,h4,card_empty] at h
  obtain ⟨v,hv⟩ := r51c_five_exists G hc hS
  exact ⟨by omega,r43c_ordinary_five_clean_le_one G hc hS (mem_filter.mp hv).2,⟨v,hv⟩⟩

end Main7A2
#print axioms Main7A2.r51c_excess_two
#print axioms Main7A2.r51c_full_degree_count
#print axioms Main7A2.r51c_min_five_profile
