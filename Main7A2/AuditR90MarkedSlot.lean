import Main7A2.AuditR90MarkedSlack
import Main7A2.AuditR90MarkedCredit
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_degree_identity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y) :
    edgesBetween G (FiveVertices G) (FiveVertices G) +
      edgesBetween G (FiveVertices G) (degreeClass G 6) +
      edgesBetween G (FiveVertices G) (degreeClass G 7) = 5*((FiveVertices G).card:ℤ) := by
  classical
  have hpoint (v : V) (hv : v ∈ FiveVertices G) :
      neighboursIn G (FiveVertices G) v + neighboursIn G (degreeClass G 6) v +
        neighboursIn G (degreeClass G 7) v = 5 := by
    have hv5 := (mem_filter.mp hv).2
    have hdeg := neighboursIn_univ G v
    rw [hv5] at hdeg
    norm_num at hdeg
    rw [← hdeg]
    unfold neighboursIn degreeClass FiveVertices
    simp_rw [sum_filter]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    by_cases e : G.Adj v u
    · have hlo := r68_ordinary_min_degree hc hS u
      have hhi := hc.max_degree_le u
      have h3 : G.degree u ≠ 3 := by
        intro h
        have hh := r68_cubic_neighbours_full hc hS h e.symm
        omega
      have h4 : G.degree u ≠ 4 := fun h => hn45 v u hv5 h e
      have hd : G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 := by omega
      rcases hd with h | h | h <;> simp [h,e]
    · simp [e]
  unfold edgesBetween
  rw [← sum_add_distrib,← sum_add_distrib,sum_congr rfl hpoint,sum_const,nsmul_eq_mul]
  ring

theorem budget_charge_identity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y) :
    (Budget G:ℚ) =
      4*(∑ x ∈ FiveVertices G, clmzCharge G x) +
      (edgesBetween G (FiveVertices G) (FiveVertices G):ℚ) +
      5*((ActualClean G).card:ℚ) - ((FiveVertices G).card:ℚ) -
      ∑ v ∈ MixedOwned G, MixedCost G v := by
  classical
  have hp := five_credit_identity hc hS hn45
  rw [credit_partition] at hp
  have hi := incidence_partition (G := G)
  have hd := five_degree_identity hc hS hn45
  rw [edgesBetween_comm G (FiveVertices G) (degreeClass G 7),hi] at hd
  have hd' : (edgesBetween G (FiveVertices G) (FiveVertices G):ℚ) +
      (edgesBetween G (FiveVertices G) (degreeClass G 6):ℚ) +
      ((edgesBetween G (PureOwned G) (FiveVertices G):ℚ) +
        (edgesBetween G (MixedOwned G) (FiveVertices G):ℚ)) =
        5*((FiveVertices G).card:ℚ) := by exact_mod_cast hd
  have hmix : (∑ v ∈ MixedOwned G, MixedCost G v) =
      4*(∑ v ∈ MixedOwned G, FiveCredit G v) -
        (edgesBetween G (MixedOwned G) (FiveVertices G):ℚ) := by
    unfold MixedCost
    rw [sum_sub_distrib,← mul_sum]
    unfold edgesBetween
    push_cast
    rfl
  rw [hmix]
  unfold Budget PureCapacity
  push_cast
  linarith

/-- R66 global marked-slot inequality in exact rational form.
The doubled internal edge count is edgesBetween A A, so no
independent-owner assumption is imposed. -/
theorem marked_slot (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hn45 : ∀ x y, G.degree x = 5 → G.degree y = 4 → ¬ G.Adj x y) :
    ((FiveVertices G).card:ℚ) + (∑ v ∈ MixedOwned G, MixedCost G v) +
      (edgesBetween G (MarkedSix G) (Low G):ℚ) +
      (edgesBetween G (MarkedSix G) (DoubleFull G):ℚ) ≤
      4*(∑ x ∈ FiveVertices G, clmzCharge G x) +
      (edgesBetween G (FiveVertices G) (FiveVertices G):ℚ) +
      5*((ActualClean G).card:ℚ) := by
  have hs := global_slack hc
  have hn : 0 ≤ ∑ s ∈ MarkedSix G, Slack G s :=
    sum_nonneg (fun s hm => slack_nonneg hc hm)
  have h : edgesBetween G (MarkedSix G) (Low G) + edgesBetween G (MarkedSix G) (DoubleFull G) ≤ Budget G := by omega
  have hq : (edgesBetween G (MarkedSix G) (Low G):ℚ) +
    (edgesBetween G (MarkedSix G) (DoubleFull G):ℚ) ≤ (Budget G:ℚ) := by exact_mod_cast h
  rw [budget_charge_identity hc hS hn45] at hq
  linarith

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.five_degree_identity
#print axioms Main7A2.AuditSpecial.MarkedBudget.budget_charge_identity
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_slot
