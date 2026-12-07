import Main7A2.AuditR67C5Closed
import Main7A2.R42CProtectedVacancyNormalize
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- No special centres or degree two remain in a low-excess graph. -/
theorem r43c_ordinary_gateway (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    parentSet G = ∅ ∧ clmzB G = ∅ ∧ clmzC G = ∅ ∧
      (∀ v, 3 ≤ G.degree v) ∧ (∀ v, 0 ≤ clmzCharge G v) := by
  have hA := no_parents_low_excess hc hS
  have hB := no_B_at_low_excess hc hS
  have hC := r67_C_empty_low_excess hc hS
  have h := hS
  rw [defectSum_eq] at h
  unfold edgeCount vertexCount at h
  refine ⟨hA,hB,hC,?_,?_⟩
  · intro v
    have hmin := critical_min_degree_two G hc v
    have hn := no_two_at_low_excess hc h v
    omega
  · intro v
    have hn := balanced_charge_all_nonneg hc v
    rwa [balanced_eq_original_no_C hC v] at hn

theorem r43c_ordinary_clean_ge_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : w ∈ ActualClean G) : 1 ≤ clmzCharge G w := by
  obtain ⟨hA,hB,hC,_,_⟩ := r43c_ordinary_gateway G hc hS
  obtain ⟨_,h7,hL⟩ := mem_filter.mp hw
  exact clean_charge_ge_one h7 hL (fun v _ => by simp [hA,hB,hC])

/-- Clean, four, and five charges are competing for the same
two units. There are no hidden special-transfer terms. -/
theorem r43c_ordinary_joint_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ((ActualClean G).card : ℚ) + (∑ v ∈ degreeClass G 4, clmzCharge G v) +
      (∑ v ∈ FiveVertices G, clmzCharge G v) ≤ 2 := by
  classical
  let Z := ActualClean G
  let Q := degreeClass G 4
  let F := FiveVertices G
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hZQ : Disjoint Z Q := by
    apply disjoint_left.mpr
    intro w hw hq
    have h7 := (mem_filter.mp hw).2.1
    have h4 := (mem_degreeClass G w 4).1 hq
    omega
  have hUF : Disjoint (Z ∪ Q) F := by
    apply disjoint_left.mpr
    intro w hw hf
    have h5 := (mem_filter.mp hf).2
    rcases mem_union.mp hw with h | h
    · have h7 := (mem_filter.mp h).2.1
      omega
    · have h4 := (mem_degreeClass G w 4).1 h
      omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G)
    (subset_univ ((Z ∪ Q) ∪ F)) (fun w _ _ => hnon w)
  rw [sum_union hUF,sum_union hZQ] at hle
  have hclean := sum_le_sum (s := Z) (fun w hw => r43c_ordinary_clean_ge_one G hc hS hw)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hclean
  have ht := pure_charge_total_le_two hS
  change (Z.card:ℚ) ≤ ∑ w ∈ Z, clmzCharge G w at hclean
  change (∑ w ∈ Z, clmzCharge G w) + (∑ w ∈ Q, clmzCharge G w) +
    (∑ w ∈ F, clmzCharge G w) ≤ ∑ w, clmzCharge G w at hle
  change (Z.card:ℚ) + (∑ w ∈ Q, clmzCharge G w) + (∑ w ∈ F, clmzCharge G w) ≤ 2
  linarith

theorem r43c_ordinary_clean_le_two (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (ActualClean G).card ≤ 2 := by
  have hb := r43c_ordinary_joint_budget G hc hS
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v := sum_nonneg (fun v _ => hn v)
  have h5 : 0 ≤ ∑ v ∈ FiveVertices G, clmzCharge G v := sum_nonneg (fun v _ => hn v)
  have hq : ((ActualClean G).card:ℚ) ≤ 2 := by linarith
  exact_mod_cast hq

theorem r43c_ordinary_five_clean_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : G.degree y = 5) :
    (ActualClean G).card ≤ 1 := by
  have hb := r43c_ordinary_joint_budget G hc hS
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v := sum_nonneg (fun v _ => hn v)
  have hyF : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
  have h5 := single_le_sum (f := clmzCharge G) (fun v _ => hn v) hyF
  have hp := five_charge_strict_positive hc hy
  have hq : ((ActualClean G).card:ℚ) < 2 := by linarith
  have hN : (ActualClean G).card < 2 := by exact_mod_cast hq
  omega

end Main7A2
#print axioms Main7A2.r43c_ordinary_gateway
#print axioms Main7A2.r43c_ordinary_clean_ge_one
#print axioms Main7A2.r43c_ordinary_joint_budget
#print axioms Main7A2.r43c_ordinary_clean_le_two
#print axioms Main7A2.r43c_ordinary_five_clean_le_one
