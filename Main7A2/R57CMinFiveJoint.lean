import Main7A2.R57CMinFiveIncidence
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The paper's incidence bound I <= J+8-a+c+2e, with 2e
represented by the actual ordered five-to-five incidence count. -/
theorem r57c_min_five_joint_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    let A := degreeClass G 5
    let W := degreeClass G 6
    let Q := degreeClass G 7
    edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) +
      ((ActualClean G).card:ℤ) + edgesBetween G A A := by
  classical
  dsimp only
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have hd (v : V) (hv : v ∈ A) :
      neighboursIn G A v + neighboursIn G W v + neighboursIn G Q v = 5 := by
    have h := r57c_min_five_partition hc hmin v
    rw [(mem_degreeClass G v 5).1 hv] at h
    exact h
  have he : edgesBetween G A A + edgesBetween G A W + edgesBetween G A Q = 5*(A.card:ℤ) := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _v ∈ A, (5:ℤ) := sum_congr rfl hd
      _ = _ := by simp [mul_comm]
  have hcap := r57c_full_incidence_capacity hc hmin
  change edgesBetween G A Q + edgesBetween G W Q ≤ 4*(Q.card:ℤ) + _ at hcap
  have hq := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hq
  have hq' : (Q.card:ℤ) = (A.card:ℤ) + 2 := by exact_mod_cast hq
  change edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) + _ + edgesBetween G A A
  omega

/-- If the remaining three-five-neighbour exclusion holds, the paper's
global six-vertex bound follows. No incidence estimate is assumed. -/
theorem r57c_independent_six_count_of_load (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (hload : ∀ v, G.degree v = 6 → neighboursIn G (degreeClass G 5) v ≤ 2) :
    ((degreeClass G 6).card:ℤ) ≤ 8 - ((degreeClass G 5).card:ℤ) + ((ActualClean G).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  have hzero : edgesBetween G A A = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have he : A.filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      exact hind v u ((mem_degreeClass G v 5).1 hv)
        ((mem_degreeClass G u 5).1 (mem_filter.mp hu).1) (mem_filter.mp hu).2
    simp [he]
  have hpoint (v : V) (hv : v ∈ W) :
      neighboursIn G A v ≤ if ∃ a ∈ A, G.Adj v a then (2:ℤ) else 0 := by
    by_cases h : ∃ a ∈ A, G.Adj v a
    · simpa [h] using hload v ((mem_degreeClass G v 6).1 hv)
    · have he : A.filter (G.Adj v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact h ⟨u,(mem_filter.mp hu).1,(mem_filter.mp hu).2⟩
      rw [r35c_neighboursIn_card,he]
      simp [h]
  have hs := sum_le_sum (s := W) hpoint
  rw [← sum_filter,sum_const,nsmul_eq_mul] at hs
  change edgesBetween G W A ≤ (R.card:ℤ)*2 at hs
  rw [edgesBetween_comm G W A] at hs
  have hcap := r57c_min_five_joint_incidence hc hS hmin
  change edgesBetween G W Q ≤ edgesBetween G A W + 8 - (A.card:ℤ) + _ + edgesBetween G A A at hcap
  rw [hzero,add_zero] at hcap
  have hlo := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q at hlo
  have hr : (R.card:ℤ) ≤ W.card := by exact_mod_cast card_filter_le W _
  change (W.card:ℤ) ≤ 8 - (A.card:ℤ) + _
  omega

end Main7A2
#print axioms Main7A2.r57c_min_five_joint_incidence
#print axioms Main7A2.r57c_independent_six_count_of_load
