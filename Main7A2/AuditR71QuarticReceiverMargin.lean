import Main7A2.AuditR70CubicStrictBudget
import Main7A2.R46CNoFiveTypeClosure
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r71_no_clean_quartic_all_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    {v : V} (hv : G.degree v = 4) : (fullNeighbours G v).card = 4 := by
  classical
  have hs : fullNeighbours G v ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
  have hle := card_le_card hs
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv] at hle
  by_contra hn
  obtain ⟨s,hsN,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
  have e := (G.mem_neighborFinset v s).1 hsN
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le s
  have hn5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs6 : G.degree s = 6 := by omega
  have h := Main7A2.r46c_six_four_clean_lower G hc hv hs6 e
  rw [r35c_neighboursIn_card] at h
  have hZ : ((ActualClean G).filter (G.Adj s)).card ≤ (ActualClean G).card := card_filter_le _ _
  omega

theorem r71_all_full_private_four_margin (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 4)
    (hp : (PrivateFourSlots G v).Nonempty) : (1/2:ℚ) ≤ clmzCharge G v := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hi := four_weighted_capacity_identity hc hv
    (fun w e h => r44c_no_tight45 G hc hS hv h e)
  change clmzCharge G v = -2 + (F.card:ℚ)/3 + 2*(P.card:ℚ)/3 + (H.card:ℚ)/6 at hi
  have hF : F.card = 4 := hf
  have hP : 0 < P.card := card_pos.mpr hp
  have hH : (0:ℚ) ≤ H.card := by positivity
  by_cases hs : ∃ w ∈ F, 3 ≤ (lowHits G w).card
  · obtain ⟨w,hw,hw3⟩ := hs
    have hsub : F.erase w ⊆ P := by
      intro u hu
      obtain ⟨hun,huF⟩ := mem_erase.mp hu
      have h := r39c_four_saturated_all_other_private hc hv hw hw3 u huF hun
      exact mem_filter.mpr ⟨huF,by rw [h,card_singleton]⟩
    have hcP := card_le_card hsub
    rw [card_erase_of_mem hw,hF] at hcP
    have hq : (3:ℚ) ≤ P.card := by exact_mod_cast hcP
    rw [hF] at hi
    linarith
  · have hcover : F ⊆ P ∪ H := by
      intro w hw
      have hlo := (four_full_low_card hc hv hw).1
      have hhi : ¬ 3 ≤ (lowHits G w).card := fun h => hs ⟨w,hw,h⟩
      have hh : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
      rcases hh with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
    have hle := card_le_card hcover
    have hU := card_union_le P H
    have hq : (4:ℚ) ≤ (P.card:ℚ) + H.card := by exact_mod_cast (show 4 ≤ P.card + H.card by omega)
    have hpos : (1:ℚ) ≤ P.card := by exact_mod_cast hP
    rw [hF] at hi
    linarith

/-- An odd number of private five receivers forces at least one
five owner outside the zero-slack two-full type. -/
theorem r71_three_receivers_extra (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 3) :
    (OrdinaryFiveExtra G).Nonempty := by
  classical
  by_contra hn
  have h (y : V) (hy : y ∈ FiveVertices G) : ((PNeighbours G y).card:ℚ) = 2 := by
    have hy5 := (mem_filter.mp hy).2
    have hf : (fullNeighbours G y).card = 2 := by
      by_contra hne
      exact hn ⟨y,mem_filter.mpr ⟨hy,hne⟩⟩
    have hlow := five_two_full_two_receivers hc hy5 hf
      (fun w e hw => r44c_no_tight45 G hc hS hw hy5 e.symm)
    have hsub : PNeighbours G y ⊆ fullNeighbours G y := by
      intro w hw
      obtain ⟨hwP,e⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨e,(mem_filter.mp hwP).2.1⟩
    have hhi := card_le_card hsub
    rw [hf] at hhi
    have he : (PNeighbours G y).card = 2 := by omega
    rw [he]
    norm_num
  have hs := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  change (∑ y ∈ FiveVertices G, ((PNeighbours G y).card:ℚ)) = _ at hs
  rw [sum_congr rfl h,hp] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hq : (FiveVertices G).card * 2 = 3 := by exact_mod_cast hs
  omega

theorem r71_three_receivers_no_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 3)
    {w v : V} (hw : G.degree w = 7) (hv : G.degree v = 4) :
    lowHits G w ≠ {v} := by
  classical
  intro hL
  have hvL : v ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w v).1 hvL).1.symm
  have hwP : w ∈ PrivateFourSlots G v :=
    mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw⟩,by rw [hL,card_singleton]⟩
  have hm := r71_all_full_private_four_margin hc hS hv
    (r71_no_clean_quartic_all_full hc hS hz hv) ⟨w,hwP⟩
  obtain ⟨y,hy⟩ := r71_three_receivers_extra hc hS hp
  obtain ⟨hyF,hyne⟩ := mem_filter.mp hy
  have hsl := r68_non_two_full_five_slack hc (r67_C_empty_low_excess hc hS)
    (mem_filter.mp hyF).2 hyne
  have hs := single_le_sum (f := WeightedFiveSlack G)
    (fun u hu => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hu) hyF
  have hid := weighted_five_slack_sum hc (all_C5_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hp] at hid
  norm_num at hid
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz] at hb
  norm_num at hb
  have h4 := single_le_sum (f := clmzCharge G)
    (fun u _ => r68_ordinary_nonneg hc hS u) ((mem_degreeClass G v 4).2 hv)
  linarith

theorem r71_one_clean_two_receivers_no_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 1)
    (hp : (ActualFiveReceivers G).card = 2)
    {w v : V} (hw : G.degree w = 7) (hv : G.degree v = 4) :
    lowHits G w ≠ {v} := by
  classical
  intro hL
  have hvL : v ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w v).1 hvL).1.symm
  have hwP : w ∈ PrivateFourSlots G v :=
    mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw⟩,by rw [hL,card_singleton]⟩
  have hb := r43c_ordinary_joint_budget G hc hS
  have h5 := aggregate_five_payment_all hc (all_C5_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hp] at h5
  rw [hz] at hb
  norm_num at h5 hb
  have h4 := single_le_sum (f := clmzCharge G)
    (fun u _ => r68_ordinary_nonneg hc hS u) ((mem_degreeClass G v 4).2 hv)
  have hsmall : clmzCharge G v < (1/3:ℚ) := by linarith
  obtain ⟨hf,_⟩ := r40c_small_private_four_two_full G hc hv
    (fun u e hu => r44c_no_tight45 G hc hS hv hu e) ⟨w,hwP⟩ hsmall
  have h := Main7A2.r46c_H_forces_two_clean G hc hS hv hf
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r71_no_clean_quartic_all_full
#print axioms Main7A2.AuditSpecial.r71_all_full_private_four_margin
#print axioms Main7A2.AuditSpecial.r71_three_receivers_extra
#print axioms Main7A2.AuditSpecial.r71_three_receivers_no_private_four
#print axioms Main7A2.AuditSpecial.r71_one_clean_two_receivers_no_private_four
