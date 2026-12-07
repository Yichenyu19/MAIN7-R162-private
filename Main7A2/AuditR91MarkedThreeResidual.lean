import Main7A2.AuditR90MarkedSlot
import Main7A2.R51CPaperInterface
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R51 already rules out all low legs at marked six vertices.
Reuse the actual ordinary gateway rather than reprove it. -/
theorem marked_low_zero (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    edgesBetween G (MarkedSix G) (Low G) = 0 := by
  classical
  unfold edgesBetween
  apply sum_eq_zero
  intro s hs
  have hs6 := (mem_degreeClass G s 6).1 (mem_filter.mp hs).1
  rw [r35c_neighboursIn_card]
  have he : (Low G).filter (G.Adj s) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hv4 := (mem_filter.mp (mem_filter.mp hv).1).2
    have hv3 : 3 ≤ G.degree v := r68_ordinary_min_degree hc hS v
    have e := (mem_filter.mp hv).2
    by_cases h : G.degree v = 3
    · have h7 := r68_cubic_neighbours_full hc hS h e.symm
      omega
    · have h4 : G.degree v = 4 := by omega
      have h7 := r51c_quartic_all_full G hc hS h4 s e.symm
      omega
  simp [he]

/-- Sum the physical three-full-neighbour guarantee at each mark. -/
theorem marked_full_lower (hc : SevenCritical G) :
    3*((MarkedSix G).card:ℤ) ≤ edgesBetween G (MarkedSix G) (degreeClass G 7) := by
  classical
  have h (s : V) (hs : s ∈ MarkedSix G) :
      (3:ℤ) ≤ neighboursIn G (degreeClass G 7) s := by
    obtain ⟨_,x,hx,e⟩ := mem_filter.mp hs
    have h := full_count_val G hc e
    rw [hx] at h
    norm_num at h
    omega
  unfold edgesBetween
  simpa [mul_comm] using sum_le_sum (s := MarkedSix G) h

def SingleLowFull (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 7 \ PureFull G) \ DoubleFull G

/-- Exact partition, independent of the later quartic-Q3 exclusion. -/
theorem marked_full_split :
    edgesBetween G (MarkedSix G) (degreeClass G 7) =
      edgesBetween G (MarkedSix G) (PureFull G) +
      edgesBetween G (MarkedSix G) (DoubleFull G) +
      edgesBetween G (MarkedSix G) (SingleLowFull G) := by
  classical
  have hp : PureFull G ⊆ degreeClass G 7 := filter_subset _ _
  have hd : DoubleFull G ⊆ degreeClass G 7 \ PureFull G := by
    intro v hv
    obtain ⟨h7,h2⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨h7,?_⟩
    intro h
    have h0 := (mem_filter.mp h).2
    omega
  have h1 := r76_edgesBetween_sdiff_add (G := G) hp (MarkedSix G)
  have h2 := r76_edgesBetween_sdiff_add (G := G) hd (MarkedSix G)
  change edgesBetween G (SingleLowFull G) (MarkedSix G) +
    edgesBetween G (DoubleFull G) (MarkedSix G) =
    edgesBetween G (degreeClass G 7 \ PureFull G) (MarkedSix G) at h2
  rw [edgesBetween_comm G (MarkedSix G) (degreeClass G 7),
      edgesBetween_comm G (MarkedSix G) (PureFull G),
      edgesBetween_comm G (MarkedSix G) (DoubleFull G),
      edgesBetween_comm G (MarkedSix G) (SingleLowFull G)]
  omega

/-- The physical part of the third marked-slack bound, with
the entire residual support incidence retained exactly.
No triple-support reduction is assumed. -/
theorem marked_three_residual (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    3*((MarkedSix G).card:ℤ) ≤
      edgesBetween G (FiveVertices G) (degreeClass G 6) + 2*Budget G +
      edgesBetween G (MarkedSix G) (SingleLowFull G) := by
  have h1 := marked_full_lower hc
  rw [marked_full_split,slack_sum_identity,marked_low_zero hc hS] at h1
  have h2 := global_slack hc
  rw [marked_low_zero hc hS] at h2
  have h3 : 0 ≤ ∑ s ∈ MarkedSix G, Slack G s :=
    sum_nonneg (fun s hs => slack_nonneg hc hs)
  omega

/-- Shared marks, each owner in turn: the paper's two common
pure-neighbour bounds, using the stronger same-table theorem. -/
theorem shared_owner_common_bounds (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (hs : G.degree s = 6) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (ex : G.Adj s x) (ey : G.Adj s y) :
    ((((PureFull G).filter (G.Adj s)).filter (G.Adj x)).card:ℤ) ≤ Slack G s ∧
    ((((PureFull G).filter (G.Adj s)).filter (G.Adj y)).card:ℤ) ≤ Slack G s := by
  have hys : y ≠ s := ey.ne.symm
  have hxs : x ≠ s := ex.ne.symm
  have h1 := cross_common_row hc hS ey hs hy hxs hxy hx
  have h2 := cross_common_row hc hS ex hs hx hys hxy.symm hy
  rw [if_pos ex] at h1
  rw [if_pos ey] at h2
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_low_zero
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_full_lower
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_full_split
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_three_residual
#print axioms Main7A2.AuditSpecial.MarkedBudget.shared_owner_common_bounds
