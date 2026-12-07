import Main7A2.AuditR96FiveMargins
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A triple-mark row is exactly three five legs and three pure full legs. -/
theorem r96_triple_mark_row (hc : SevenCritical G) {s : V}
    (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s) :
    ((FiveVertices G).filter (G.Adj s)).card = 3 ∧
    ((PureFull G).filter (G.Adj s)).card = 3 ∧ Slack G s = 0 := by
  classical
  have hpos : 0 < ((FiveVertices G).filter (G.Adj s)).card := by
    rw [r35c_neighboursIn_card] at ht
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  obtain ⟨hx,e⟩ := mem_filter.mp hx
  have hm : s ∈ MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs,x,(mem_filter.mp hx).2,e⟩
  have hrow := marked_row hc hm
  have hd := four_class_degree hc s
  have hP : neighboursIn G (PureFull G) s ≤ neighboursIn G (degreeClass G 7) s := by
    simp only [r35c_neighboursIn_card]
    exact_mod_cast card_le_card (filter_subset_filter _ (show PureFull G ⊆ degreeClass G 7 from filter_subset _ _))
  have hL : 0 ≤ neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  have hD : 0 ≤ neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have h6 : 0 ≤ neighboursIn G (degreeClass G 6) s := by rw [r35c_neighboursIn_card]; positivity
  have hA3 : neighboursIn G (FiveVertices G) s = 3 := by omega
  have hP3 : neighboursIn G (PureFull G) s = 3 := by omega
  have hsl : Slack G s = 0 := by unfold Slack; omega
  rw [r35c_neighboursIn_card] at hA3 hP3
  exact ⟨by omega,by omega,hsl⟩

/-- Every five-owner hits at most one of the three pure full legs;
the three owners at the mark hit none. -/
theorem r96_triple_mark_owner_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s y : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s)
    (hy : G.degree y = 5) :
    (((PureFull G).filter (G.Adj s)).filter (G.Adj y)).card ≤ 1 ∧
    (G.Adj s y → (((PureFull G).filter (G.Adj s)).filter (G.Adj y)).card = 0) := by
  classical
  obtain ⟨hA,_,hsl⟩ := r96_triple_mark_row hc hs ht
  obtain ⟨x,hx,hxn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y}:Finset V).card < ((FiveVertices G).filter (G.Adj s)).card by simp [hA])
  obtain ⟨hxA,ex⟩ := mem_filter.mp hx
  have hx5 := (mem_filter.mp hxA).2
  have hxy : y ≠ x := by intro h; exact hxn (by simp [h])
  have hys : y ≠ s := by intro h; rw [h,hs] at hy; omega
  have h := cross_common_row hc hS ex hs hx5 hys hxy hy
  rw [hsl] at h
  have hK : (0:ℤ) ≤ ((CrossTargets G s x).card:ℤ) := by positivity
  constructor
  · by_cases e : G.Adj s y <;> simp [e] at h <;> omega
  · intro e
    simp [e] at h
    omega

/-- All external five-owners have a combined charge of at most one,
and their number is at most four. A triple mark leaves no clean full vertex. -/
theorem r96_triple_mark_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (ht : 3 ≤ neighboursIn G (FiveVertices G) s) :
    let X := (FiveVertices G).filter (G.Adj s)
    let O := FiveVertices G \ X
    (1:ℚ) ≤ ∑ x ∈ X, clmzCharge G x ∧
    (∑ x ∈ O, clmzCharge G x) + ((ActualClean G).card:ℚ) ≤ 1 ∧
    O.card ≤ 4 := by
  classical
  dsimp only
  let X := (FiveVertices G).filter (G.Adj s)
  let O := FiveVertices G \ X
  obtain ⟨hX,_,_⟩ := r96_triple_mark_row hc hs ht
  have hX3 : X.card = 3 := hX
  have hpoint (x : V) (hx : x ∈ X) : (1/3:ℚ) ≤ clmzCharge G x :=
    r96_marked_five_third hc hS (mem_filter.mp (mem_filter.mp hx).1).2 hs (mem_filter.mp hx).2.symm
  have hxsum := sum_le_sum (s := X) hpoint
  simp only [sum_const,nsmul_eq_mul,hX3] at hxsum
  norm_num at hxsum
  have hsub : X ⊆ FiveVertices G := filter_subset _ _
  have hsplit := sum_sdiff (f := clmzCharge G) hsub
  change (∑ x ∈ O, clmzCharge G x)+(∑ x ∈ X, clmzCharge G x)=_ at hsplit
  have hq := Main7A2.r43c_ordinary_joint_budget G hc hS
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v _ => r68_ordinary_nonneg hc hS v)
  have hOsum : (∑ x ∈ O, clmzCharge G x) + ((ActualClean G).card:ℚ) ≤ 1 := by linarith
  have hO := sum_le_sum (s := O) (fun v hv => r94_five_quarter hc hS (mem_filter.mp (mem_sdiff.mp hv).1).2)
  simp only [sum_const,nsmul_eq_mul] at hO
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hOq : (O.card:ℚ) ≤ 4 := by linarith
  exact ⟨hxsum,hOsum,by exact_mod_cast hOq⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_mark_row
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_mark_owner_cap
#print axioms Main7A2.AuditSpecial.MarkedBudget.r96_triple_mark_budget
