import Main7A2.R40CQuarticSlackBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A private quartic at charge below one third, without a five
neighbour, necessarily has exactly two full and two six neighbours.
This upgrades the former zero-charge signature analysis to an interval. -/
theorem r40c_small_private_four_two_full (hc : SevenCritical G)
    {v : V} (hv : G.degree v = 4)
    (hn5 : ∀ w, G.Adj v w → G.degree w ≠ 5)
    (hp : (PrivateFourSlots G v).Nonempty)
    (hcharge : clmzCharge G v < (1/3:ℚ)) :
    (fullNeighbours G v).card = 2 ∧ (PrivateFourSlots G v).card = 2 := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hPH : Disjoint P H := by
    apply disjoint_left.mpr
    intro w hw hh
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hh).2
    omega
  have hsum := card_le_card (show P ∪ H ⊆ F from union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hPH] at hsum
  have hFN : F ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
  have hfmax := card_le_card hFN
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv] at hfmax
  have hpos : 0 < P.card := card_pos.mpr hp
  have he := four_weighted_capacity_identity hc hv hn5
  have hsmall : 2*F.card + 4*P.card + H.card < 14 := by
    have hq : 2*(F.card:ℚ) + 4*(P.card:ℚ) + (H.card:ℚ) < 14 := by
      change clmzCharge G v = -2 + (F.card:ℚ)/3 + 2*(P.card:ℚ)/3 + (H.card:ℚ)/6 at he
      linarith
    exact_mod_cast hq
  have hnon : 12 ≤ 2*F.card + 4*P.card + H.card :=
    (four_nonneg_iff_capacity hc hv hn5).1 (four_charge_nonneg hc hv)
  have hex (w : V) (hw : G.Adj v w) : G.degree w = 6 ∨ G.degree w = 7 := by
    have hsum := critical_adj_degree_sum G hc hw
    have hmax := hc.max_degree_le w
    have hn := hn5 w hw
    omega
  by_cases hf4 : F.card = 4
  · by_cases hsat : ∃ w ∈ F, 3 ≤ (lowHits G w).card
    · obtain ⟨w,hw,hs⟩ := hsat
      have hsub : F.erase w ⊆ P := by
        intro u hu
        obtain ⟨huw,huF⟩ := mem_erase.mp hu
        have h := r39c_four_saturated_all_other_private hc hv hw hs u huF huw
        exact mem_filter.mpr ⟨huF,by rw [h,card_singleton]⟩
      have hc' := card_le_card hsub
      rw [card_erase_of_mem hw,hf4] at hc'
      omega
    · have hU : P ∪ H = F := by
        apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
        intro w hw
        have hlo := (four_full_low_card hc hv hw).1
        have hhi : ¬ 3 ≤ (lowHits G w).card := fun h => hsat ⟨w,hw,h⟩
        have hd : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
        rcases hd with hd | hd
        · exact mem_union_left _ (mem_filter.mpr ⟨hw,hd⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hw,hd⟩)
      have hc' := congrArg Finset.card hU
      rw [card_union_of_disjoint hPH,hf4] at hc'
      omega
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (G.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
  have ev := (G.mem_neighborFinset v w).1 hw
  have hw6 := (hex w ev).resolve_right (fun h => hn ((mem_fullNeighbours G v w).2 ⟨ev,h⟩))
  let R : FourSixRoot G w v := ⟨ev.symm,hw6,hv⟩
  have hfmin : 2 ≤ F.card := R.full_count_ge_two hc
  have hf3 : F.card ≠ 3 := by
    intro hf
    obtain ⟨S,hSsub,hpriv,hcnt⟩ := four_six_at_least_two_private hc R (by change 3 ≤ F.card; omega)
    have hs : S ⊆ P := by
      intro u hu
      exact mem_filter.mpr ⟨hSsub hu,by rw [hpriv u hu,card_singleton]⟩
    have hh := card_le_card hs
    omega
  change F.card = 2 ∧ P.card = 2
  omega

theorem r40c_private_four_gap_one_two_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1)
    {v : V} (hv : G.degree v = 4) (hp : (PrivateFourSlots G v).Nonempty) :
    (fullNeighbours G v).card = 2 ∧ (PrivateFourSlots G v).card = 2 := by
  have h4 : ∀ w, G.Adj v w → G.degree w ≠ 5 := by
    intro w e hw
    have h := r62_two_clean_tight45_requires_gap hc hS hz hv hw e
    omega
  have hb := r40c_quartic_charge_le_gap G hc hS hC hz hv
  have hq : ((clmzC G).card : ℚ) ≤ 2*((ActualFiveReceivers G).card:ℚ) + 1 := by exact_mod_cast hgap
  exact r40c_small_private_four_two_full G hc hv h4 hp (by linarith)

end Main7A2
#print axioms Main7A2.r40c_small_private_four_two_full
#print axioms Main7A2.r40c_private_four_gap_one_two_full
