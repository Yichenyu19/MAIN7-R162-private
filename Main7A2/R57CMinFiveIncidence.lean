import Main7A2.R57CIndependentPayment
import Main7A2.AuditR80R66AppendixPClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact degree partition in A2's minimum-five branch. -/
theorem r57c_min_five_partition (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v) (v : V) :
    neighboursIn G (degreeClass G 5) v + neighboursIn G (degreeClass G 6) v +
    neighboursIn G (degreeClass G 7) v = (G.degree v:ℤ) := by
  classical
  rw [← neighboursIn_univ G v]
  unfold neighboursIn degreeClass
  simp_rw [sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have hlo := hmin u
  have hhi := hc.max_degree_le u
  have hd : G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 := by omega
  rcases hd with h | h | h <;> simp [h] <;> split_ifs <;> simp_all

theorem r57c_min_five_order (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    Fintype.card V = 2*(degreeClass G 5).card + 2 + (degreeClass G 6).card := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have he : A ∪ W ∪ Q = univ := by
    ext v
    simp only [A,W,Q,mem_union,mem_degreeClass,mem_univ,iff_true]
    have h := hmin v
    have h' := hc.max_degree_le v
    omega
  have hd : Disjoint A W := by
    apply disjoint_left.mpr
    intro v h1 h2
    have h := (mem_degreeClass G v 5).1 h1
    have h' := (mem_degreeClass G v 6).1 h2
    omega
  have hd' : Disjoint (A ∪ W) Q := by
    apply disjoint_left.mpr
    intro v h1 h2
    have h := (mem_degreeClass G v 7).1 h2
    rcases mem_union.mp h1 with h1 | h1
    · have h' := (mem_degreeClass G v 5).1 h1
      omega
    · have h' := (mem_degreeClass G v 6).1 h1
      omega
  have hn := congrArg card he
  rw [card_union_of_disjoint hd',card_union_of_disjoint hd,card_univ] at hn
  have hq := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hq
  change Q.card = A.card + 2 at hq
  change Fintype.card V = 2*A.card + 2 + W.card
  omega

/-- The lower six-to-full incidence bound I >= 2w+h, from actual
VAL at marked rows. No upper bound on their five-degree load needed. -/
theorem r57c_six_full_incidence (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v) :
    let W := degreeClass G 6
    let A := degreeClass G 5
    let Q := degreeClass G 7
    let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
    2*(W.card:ℤ) + (R.card:ℤ) ≤ edgesBetween G W Q := by
  classical
  dsimp only
  let W := degreeClass G 6
  let A := degreeClass G 5
  let Q := degreeClass G 7
  have hpoint (v : V) (hv : v ∈ W) :
      (2:ℤ) + (if ∃ a ∈ A, G.Adj v a then 1 else 0) ≤ neighboursIn G Q v := by
    by_cases hm : ∃ a ∈ A, G.Adj v a
    · simp only [hm,if_pos]
      obtain ⟨a,ha,e⟩ := hm
      have hd := (mem_degreeClass G a 5).1 ha
      have h := full_count_val G hc e
      change 8 ≤ (G.degree a:ℤ) + neighboursIn G Q v at h
      omega
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; have h := hmin v; omega)
      have h := full_count_two G hc ((G.mem_neighborFinset v a).1 ha)
      simp only [hm,if_neg,add_zero]
      exact h
  have hs := sum_le_sum (s := W) hpoint
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter] at hs
  simp at hs
  simpa [edgesBetween,W,A,Q,mul_comm] using hs

/-- Upper full-side capacity from VAL and the actual clean count.
This counts all 5--7 and 6--7 edges together. -/
theorem r57c_full_incidence_capacity (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v) :
    edgesBetween G (degreeClass G 5) (degreeClass G 7) +
      edgesBetween G (degreeClass G 6) (degreeClass G 7) ≤
      4*((degreeClass G 7).card:ℤ) + ((ActualClean G).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have hpoint (v : V) (hv : v ∈ Q) :
      neighboursIn G A v + neighboursIn G W v ≤
        4 + (if v ∈ ActualClean G then (1:ℤ) else 0) := by
    have hpart := r57c_min_five_partition hc hmin v
    have hv7 := (mem_degreeClass G v 7).1 hv
    change neighboursIn G A v + neighboursIn G W v + neighboursIn G Q v = (G.degree v:ℤ) at hpart
    by_cases hclean : v ∈ ActualClean G
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
        rw [SimpleGraph.card_neighborFinset_eq_degree,hv7]; decide)
      have h := full_count_two G hc ((G.mem_neighborFinset v a).1 ha)
      simp only [hclean,if_pos]
      change 2 ≤ neighboursIn G Q v at h
      omega
    · have hp : (lowHits G v).Nonempty := by
        by_contra hn
        have he := not_nonempty_iff_eq_empty.mp hn
        exact hclean (mem_filter.mpr ⟨mem_univ _,hv7,by rw [he,card_empty]⟩)
      obtain ⟨a,ha⟩ := hp
      obtain ⟨e,hd⟩ := (mem_lowHits G v a).1 ha
      have h := full_count_val G hc e
      simp only [hclean,if_neg,add_zero]
      change 8 ≤ (G.degree a:ℤ) + neighboursIn G Q v at h
      omega
  have hs := sum_le_sum (s := Q) hpoint
  have hsub : ActualClean G ⊆ Q := fun v hv => (mem_degreeClass G v 7).2 (mem_filter.mp hv).2.1
  have he : Q.filter (fun v => v ∈ ActualClean G) = ActualClean G := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hsub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,he] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  rw [edgesBetween_comm G (degreeClass G 5),edgesBetween_comm G (degreeClass G 6)]
  simpa [edgesBetween,A,W,Q,mul_comm] using hs

end Main7A2
#print axioms Main7A2.r57c_min_five_partition
#print axioms Main7A2.r57c_min_five_order
#print axioms Main7A2.r57c_six_full_incidence
#print axioms Main7A2.r57c_full_incidence_capacity
