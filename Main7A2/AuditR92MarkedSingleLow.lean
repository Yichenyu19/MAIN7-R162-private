import Main7A2.AuditR91MarkedThreeResidual
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem four_class_degree (hc : SevenCritical G) (v : V) :
    neighboursIn G (Low G) v + neighboursIn G (FiveVertices G) v +
      neighboursIn G (degreeClass G 6) v + neighboursIn G (degreeClass G 7) v =
        (G.degree v : ℤ) := by
  classical
  rw [← neighboursIn_univ G v]
  unfold neighboursIn Low FiveVertices degreeClass
  simp_rw [sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have hd := hc.max_degree_le u
  by_cases h : G.degree u ≤ 4
  · have h5 : G.degree u ≠ 5 := by omega
    have h6 : G.degree u ≠ 6 := by omega
    have h7 : G.degree u ≠ 7 := by omega
    simp [h,h5,h6,h7]
  · have hh : G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 := by omega
    rcases hh with hh | hh | hh <;> simp [hh]

theorem single_low_exact {v : V} (hv : v ∈ SingleLowFull G) :
    G.degree v = 7 ∧ neighboursIn G (Low G) v = 1 := by
  obtain ⟨hA,hD⟩ := mem_sdiff.mp hv
  obtain ⟨h7,hP⟩ := mem_sdiff.mp hA
  have hn : 0 ≤ neighboursIn G (Low G) v := by rw [r35c_neighboursIn_card]; positivity
  have h0 : neighboursIn G (Low G) v ≠ 0 := fun h => hP (mem_filter.mpr ⟨h7,h⟩)
  have h2 : ¬ 2 ≤ neighboursIn G (Low G) v := fun h => hD (mem_filter.mpr ⟨h7,h⟩)
  exact ⟨(mem_degreeClass G v 7).1 h7,by omega⟩

theorem single_low_owner (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : v ∈ SingleLowFull G) :
    v ∈ privateCubicSupports G ∨
    (v ∈ MixedOwned G ∧ neighboursIn G (MarkedSix G) v ≤ 1) ∨
    (v ∈ PrivateQuarticSupports G ∧ neighboursIn G (MarkedSix G) v ≤ 2) := by
  classical
  obtain ⟨h7,hL⟩ := single_low_exact hv
  have hl : ((Low G).filter (G.Adj v)).card = 1 := by
    rw [r35c_neighboursIn_card] at hL
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < ((Low G).filter (G.Adj v)).card by omega)
  obtain ⟨huL,e⟩ := mem_filter.mp hu
  have hu4 := (mem_filter.mp huL).2
  have hu3 := r68_ordinary_min_degree hc hS u
  have hpos : 0 ≤ neighboursIn G (FiveVertices G) v := by rw [r35c_neighboursIn_card]; positivity
  have hsub : MarkedSix G ⊆ degreeClass G 6 := filter_subset _ _
  have hM : neighboursIn G (MarkedSix G) v ≤ neighboursIn G (degreeClass G 6) v := by
    rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  by_cases h3 : G.degree u = 3
  · left
    have hcu : 0 < neighboursIn G (degreeClass G 3) v := by
      rw [r35c_neighboursIn_card]
      have h := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj v)).Nonempty from
        ⟨u,mem_filter.mpr ⟨(mem_degreeClass G u 3).2 h3,e⟩⟩)
      omega
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G v 7).2 h7,hcu⟩,?_⟩
    rw [r67_C_empty_low_excess hc hS]
    simp
  have h4 : G.degree u = 4 := by omega
  have hF := full_count_val G hc e
  have hdeg := four_class_degree hc v
  rw [h4] at hF
  by_cases hj : 0 < neighboursIn G (FiveVertices G) v
  · right; left
    exact ⟨mem_filter.mpr ⟨(mem_degreeClass G v 7).2 h7,hj,by omega⟩,by omega⟩
  · right; right
    have hJ : neighboursIn G (FiveVertices G) v = 0 := by omega
    have hcnt := lowHits_split (G := G) v
    have hcard : (lowHits G v).card = 1 := by omega
    have hum : u ∈ lowHits G v := (mem_lowHits G v u).2 ⟨e,by omega⟩
    have he : lowHits G v = {u} := by
      apply eq_of_subset_of_card_le
      · exact fun w hw => by
          have h := card_le_one.mp (show (lowHits G v).card ≤ 1 by omega) w hw u hum
          simpa [h]
      · simp [hcard]
    exact ⟨mem_filter.mpr ⟨mem_univ _,h7,u,h4,he⟩,by omega⟩

/-- The last residual incidence in the marked-slack third bound
is paid by actual supports, without first excluding triple support. -/
theorem single_low_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    edgesBetween G (MarkedSix G) (SingleLowFull G) ≤
      ((MixedOwned G).card:ℤ) + 2*((PrivateQuarticSupports G).card:ℤ) +
        ((degreeClass G 3).card:ℤ) := by
  classical
  let A := SingleLowFull G
  let C := privateCubicSupports G
  let B := MixedOwned G
  let N := PrivateQuarticSupports G
  have hrow (v : V) (hv : v ∈ A) :
      neighboursIn G (MarkedSix G) v ≤
        (if v ∈ C then neighboursIn G (MarkedSix G) v else 0) +
        (if v ∈ B then (1:ℤ) else 0) + (if v ∈ N then (2:ℤ) else 0) := by
    have h0 : 0 ≤ neighboursIn G (MarkedSix G) v := by rw [r35c_neighboursIn_card]; positivity
    rcases single_low_owner hc hS hv with h | ⟨h,hcap⟩ | ⟨h,hcap⟩
    · change v ∈ C at h
      rw [if_pos h]
      split_ifs <;> omega
    · change v ∈ B at h
      rw [if_pos h]
      split_ifs <;> omega
    · change v ∈ N at h
      rw [if_pos h]
      split_ifs <;> omega
  have h := sum_le_sum (s := A) hrow
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have hC : (A.filter (fun v => v ∈ C)) ⊆ C := fun v hv => (mem_filter.mp hv).2
  have hB : (A.filter (fun v => v ∈ B)) ⊆ B := fun v hv => (mem_filter.mp hv).2
  have hN : (A.filter (fun v => v ∈ N)) ⊆ N := fun v hv => (mem_filter.mp hv).2
  have hcub := sum_le_sum_of_subset_of_nonneg (f := neighboursIn G (MarkedSix G)) hC
    (fun v _ _ => by rw [r35c_neighboursIn_card]; positivity)
  have hcb := r75_marked_cubic_edges_le hc hS
  change (∑ v ∈ C, neighboursIn G (MarkedSix G) v) ≤ _ at hcb
  have hb := card_le_card hB
  have hn := card_le_card hN
  rw [edgesBetween_comm G]
  change (∑ v ∈ A, neighboursIn G (MarkedSix G) v) ≤ (B.card:ℤ) + 2*(N.card:ℤ) +
    ((degreeClass G 3).card:ℤ)
  omega

theorem marked_three_general (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    3*((MarkedSix G).card:ℤ) ≤
      edgesBetween G (FiveVertices G) (degreeClass G 6) + 2*Budget G +
      ((MixedOwned G).card:ℤ) + 2*((PrivateQuarticSupports G).card:ℤ) +
      ((degreeClass G 3).card:ℤ) := by
  have h := marked_three_residual hc hS
  have h' := single_low_incidence hc hS
  omega

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.four_class_degree
#print axioms Main7A2.AuditSpecial.MarkedBudget.single_low_exact
#print axioms Main7A2.AuditSpecial.MarkedBudget.single_low_owner
#print axioms Main7A2.AuditSpecial.MarkedBudget.single_low_incidence
#print axioms Main7A2.AuditSpecial.MarkedBudget.marked_three_general
