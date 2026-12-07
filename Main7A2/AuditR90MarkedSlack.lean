import Main7A2.AuditR90MarkedPureCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def Slack (s : V) : ℤ :=
  neighboursIn G (PureFull G) s - neighboursIn G (FiveVertices G) s -
    neighboursIn G (Low G) s - neighboursIn G (DoubleFull G) s

def PureCapacity : ℤ :=
  5*((ActualClean G).card:ℤ) + 4*((PureOwned G).card:ℤ) -
    edgesBetween G (PureOwned G) (FiveVertices G)

def Budget : ℤ := PureCapacity G - edgesBetween G (FiveVertices G) (degreeClass G 6)

def CrossTargets (s x : V) : Finset V :=
  (MarkedSix G).filter (fun t => G.Adj s t ∧
    ∃ y, G.degree y = 5 ∧ y ≠ x ∧ G.Adj t y)

variable {G}

theorem slack_nonneg (hc : SevenCritical G) {s : V} (hs : s ∈ MarkedSix G) :
    0 ≤ Slack G s := by
  unfold Slack
  have h := marked_row hc hs
  omega

theorem slack_eq {s x : V} (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5) :
    Slack G s = (TwoProjection.Pure G s x).card - (TwoProjection.DoubleLow G s x).card -
      (TwoProjection.NonSix G s x).card - 1 := by
  have h := nonsix_eq e hx
  unfold Slack
  rw [pure_eq hs hx,double_eq hs hx]
  simp only [r35c_neighboursIn_card]
  omega

theorem slack_sum_identity :
    edgesBetween G (MarkedSix G) (PureFull G) =
      edgesBetween G (FiveVertices G) (degreeClass G 6) +
      edgesBetween G (MarkedSix G) (Low G) +
      edgesBetween G (MarkedSix G) (DoubleFull G) + ∑ s ∈ MarkedSix G, Slack G s := by
  unfold Slack
  simp_rw [sum_sub_distrib]
  change edgesBetween G (MarkedSix G) (PureFull G) = _ + _ + _ +
    (edgesBetween G (MarkedSix G) (PureFull G) - edgesBetween G (MarkedSix G) (FiveVertices G) -
      edgesBetween G (MarkedSix G) (Low G) - edgesBetween G (MarkedSix G) (DoubleFull G))
  rw [marks_cover_five_edges,edgesBetween_comm G (degreeClass G 6) (FiveVertices G)]
  ring

theorem global_slack (hc : SevenCritical G) :
    edgesBetween G (MarkedSix G) (Low G) +
      edgesBetween G (MarkedSix G) (DoubleFull G) + ∑ s ∈ MarkedSix G, Slack G s ≤ Budget G := by
  have h := global_pure_upper hc
  change edgesBetween G (MarkedSix G) (PureFull G) ≤ PureCapacity G at h
  rw [slack_sum_identity] at h
  unfold Budget
  omega

/-- Actual cross-owner witnesses, chosen once for each physical
six-neighbour. The result counts neighbours, not witnesses. -/
theorem cross_targets_data {s x : V} (hs : G.degree s = 6) (hx : G.degree x = 5) :
    CrossTargets G s x ⊆ TwoProjection.Stems G s x ∧
    (∀ v ∈ CrossTargets G s x, G.degree v = 6) ∧
    ∃ owner : V → V, ∀ v ∈ CrossTargets G s x,
      owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v) := by
  classical
  have h6 (v : V) (hv : v ∈ CrossTargets G s x) : G.degree v = 6 :=
    (mem_degreeClass G v 6).1 (mem_filter.mp (mem_filter.mp hv).1).1
  have hown (v : V) : v ∈ CrossTargets G s x →
      ∃ y, y ≠ s ∧ y ≠ x ∧ G.degree y = 5 ∧ G.Adj v y := by
    intro hv
    obtain ⟨_,_,y,hy,hyx,e⟩ := mem_filter.mp hv
    exact ⟨y,fun h => by rw [h,hs] at hy; omega,hyx,hy,e⟩
  let owner : V → V := fun v => if hv : v ∈ CrossTargets G s x then Classical.choose (hown v hv) else x
  refine ⟨?_,h6,owner,?_⟩
  · intro v hv
    exact mem_erase.mpr ⟨fun h => by have h' := h6 v hv; rw [h,hx] at h'; omega,
      (G.mem_neighborFinset s v).2 (mem_filter.mp hv).2.1⟩
  · intro v hv
    have he : owner v = Classical.choose (hown v hv) := by simp [owner,hv]
    rw [he]
    exact Classical.choose_spec (hown v hv)

theorem cross_row (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x : V} (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5) :
    ((CrossTargets G s x).card:ℤ) ≤ Slack G s := by
  classical
  obtain ⟨hsub,h6,owner,ho⟩ := cross_targets_data hs hx
  have h := TwoProjection.ordinary_cross_loss hc hS e hs hx (CrossTargets G s x) hsub h6 owner ho
  rw [slack_eq e hs hx]
  omega

theorem common_pure_eq {s x y : V} (hs : G.degree s = 6) (hx : G.degree x = 5) :
    TwoProjection.CommonPure G s x y = ((PureFull G).filter (G.Adj s)).filter (G.Adj y) := by
  unfold TwoProjection.CommonPure
  rw [pure_eq hs hx]

theorem cross_common_row (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5) :
    ((CrossTargets G s x).card:ℤ) +
      (((PureFull G).filter (G.Adj s)).filter (G.Adj y)).card +
      (if G.Adj s y then 1 else 0) ≤ Slack G s + 1 := by
  classical
  obtain ⟨hsub,h6,owner,ho⟩ := cross_targets_data hs hx
  have h := (TwoProjection.ordinary_joint_slack hc hS e hs hx
    (CrossTargets G s x) hsub h6 owner ho hys hyx hy).2
  rw [slack_eq e hs hx,← common_pure_eq hs hx]
  omega

/-- Choosing one actual owner at each marked vertex produces
one jointly valid global budget, even for shared marks. -/
theorem selected_cross_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (owner : V → V) (ho : ∀ s ∈ MarkedSix G, G.Adj s (owner s) ∧ G.degree (owner s) = 5) :
    edgesBetween G (MarkedSix G) (Low G) + edgesBetween G (MarkedSix G) (DoubleFull G) +
      ∑ s ∈ MarkedSix G, ((CrossTargets G s (owner s)).card:ℤ) ≤ Budget G := by
  classical
  have h := sum_le_sum (s := MarkedSix G) (fun s hm =>
    cross_row hc hS (ho s hm).1 ((mem_degreeClass G s 6).1 (mem_filter.mp hm).1) (ho s hm).2)
  have h' := global_slack hc
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.slack_nonneg
#print axioms Main7A2.AuditSpecial.MarkedBudget.global_slack
#print axioms Main7A2.AuditSpecial.MarkedBudget.cross_row
#print axioms Main7A2.AuditSpecial.MarkedBudget.cross_common_row
#print axioms Main7A2.AuditSpecial.MarkedBudget.selected_cross_budget
