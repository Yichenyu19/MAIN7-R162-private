import Main7A2.AuditR73MixedPrivateBudget
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r73_zero_five_slack_profile (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hs : (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤ 0)
    {y : V} (hy : G.degree y = 5) :
    (fullNeighbours G y).card = 2 ∧
      ∀ w ∈ fullNeighbours G y, lowHits G w = {y} := by
  classical
  have hsingle := single_le_sum (f := WeightedFiveSlack G)
    (fun w hw => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hw)
    (show y ∈ FiveVertices G from mem_filter.mpr ⟨mem_univ _,hy⟩)
  have hf : (fullNeighbours G y).card = 2 := by
    by_contra hn
    have hm := r68_non_two_full_five_slack hc (r67_C_empty_low_excess hc hS) hy hn
    linarith
  exact ⟨hf,five_two_full_all_private hc hy hf
    (fun w e hw => r44c_no_tight45 G hc hS hw hy e.symm)⟩

theorem r73_zero_five_slack_quartic_two_private (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hs : (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤ 0)
    {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 4) :
    2 ≤ (PrivateFourSlots G v).card := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let B := F.filter (fun w => ∃ z, z ≠ v ∧ G.Adj w z ∧ G.degree z ≤ 4)
  have hB : B.card ≤ 2 := r46c_four_strong_bad_count hc hv hf
  have hcover : F ⊆ P ∪ B := by
    intro w hw
    obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
    by_cases hL : lowHits G w = {v}
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,by rw [hL,card_singleton]⟩)
    obtain ⟨u,huv,ewu,hu⟩ := quartic_nonprivate_has_remote hv evw hL
    have hu5 : G.degree u ≠ 5 := by
      intro hu5
      have hh := (r73_zero_five_slack_profile hc hS hs hu5).2 w
        ((mem_fullNeighbours G u w).2 ⟨ewu.symm,hw7⟩)
      have hm := (mem_lowHits G w v).2 ⟨evw.symm,by omega⟩
      rw [hh,mem_singleton] at hm
      exact huv hm.symm
    exact mem_union_right _ (mem_filter.mpr ⟨hw,u,huv,ewu,by omega⟩)
  have h := card_le_card hcover
  have hh := card_union_le P B
  change F.card = 4 at hf
  change 2 ≤ P.card
  omega

/-- The (g,z,p)=(4,0,2) signature is impossible. It is not
necessary to classify the underlying six-vertex subgraph. -/
theorem r73_two_receivers_four_cubic_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2)
    (hg : (degreeClass G 3).card = 4) : False := by
  classical
  let Q := PrivateQuarticSupports G
  let O := degreeClass G 4
  have hb := r73_two_receivers_joint_private_budget hc hS hz hp
  have hmin := r73_two_receivers_four_cubic_quartic_min hc hS hz hp hg
  have hn : 0 ≤ ∑ v ∈ FiveVertices G, WeightedFiveSlack G v :=
    sum_nonneg (fun w hw => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hw)
  have hq : (2:ℚ) ≤ Q.card := by exact_mod_cast hmin
  have hq' : (Q.card:ℚ) ≤ 2 := by linarith
  have hQc : Q.card = 2 := by exact_mod_cast (show (Q.card:ℚ) = 2 by linarith)
  have hs : (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤ 0 := by linarith
  have hsum := r73_quartic_support_sum (G := G)
  change (∑ v ∈ O, ((PrivateFourSlots G v).card:ℚ)) = (Q.card:ℚ) at hsum
  have h2 (v : V) (hv : v ∈ O) : (2:ℚ) ≤ (PrivateFourSlots G v).card := by
    have hv4 := (mem_degreeClass G v 4).1 hv
    exact_mod_cast r73_zero_five_slack_quartic_two_private hc hS hs hv4
      (r71_no_clean_quartic_all_full hc hS hz hv4)
  have hOs := sum_le_sum (s := O) h2
  simp only [sum_const,nsmul_eq_mul] at hOs
  have hOq : (O.card:ℚ) ≤ 1 := by linarith
  have hO : O.card ≤ 1 := by exact_mod_cast hOq
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < Q.card by omega)
  obtain ⟨_,hw7,v,hv,hL⟩ := mem_filter.mp hw
  have hvO : v ∈ O := (mem_degreeClass G v 4).2 hv
  have hF := r71_no_clean_quartic_all_full hc hS hz hv
  have hsub : fullNeighbours G v ⊆ PrivateFourSlots G v := by
    intro u hu
    obtain ⟨evu,hu7⟩ := (mem_fullNeighbours G v u).1 hu
    have hpriv : lowHits G u = {v} := by
      by_contra hn
      obtain ⟨t,htv,eut,ht⟩ := quartic_nonprivate_has_remote hv evu hn
      have hmin := r68_ordinary_min_degree hc hS t
      have ht3 : G.degree t ≠ 3 := by
        intro h
        have hh := r68_cubic_neighbour_private hc hS h eut.symm
        have hm := (mem_lowHits G u v).2 ⟨evu.symm,by omega⟩
        rw [hh,mem_singleton] at hm
        exact htv hm.symm
      have ht4 : G.degree t ≠ 4 := by
        intro h
        exact htv (card_le_one.mp hO t ((mem_degreeClass G t 4).2 h) v hvO)
      have ht5 : G.degree t ≠ 5 := by
        intro h
        have hh := (r73_zero_five_slack_profile hc hS hs h).2 u
          ((mem_fullNeighbours G t u).2 ⟨eut.symm,hu7⟩)
        have hm := (mem_lowHits G u v).2 ⟨evu.symm,by omega⟩
        rw [hh,mem_singleton] at hm
        exact htv hm.symm
      omega
    exact mem_filter.mpr ⟨hu,by rw [hpriv,card_singleton]⟩
  have hle := card_le_card hsub
  rw [hF] at hle
  have hslots := r40c_private_four_slots_eq G hv
  rw [hslots] at hle
  have hcap : (Q.filter (G.Adj v)).card ≤ Q.card := card_filter_le _ _
  change 4 ≤ (Q.filter (G.Adj v)).card at hle
  omega

theorem r73_four_cubic_only_four_receivers (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4) :
    (ActualFiveReceivers G).card = 4 := by
  obtain ⟨hz,hp⟩ := r72_four_cubic_receiver_signature hc hS hg
  exact hp.resolve_left (fun h => r73_two_receivers_four_cubic_impossible hc hS hz h hg)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r73_zero_five_slack_profile
#print axioms Main7A2.AuditSpecial.r73_zero_five_slack_quartic_two_private
#print axioms Main7A2.AuditSpecial.r73_two_receivers_four_cubic_impossible
#print axioms Main7A2.AuditSpecial.r73_four_cubic_only_four_receivers
