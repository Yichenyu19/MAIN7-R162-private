import Main7A2.AuditR65ZeroFiveSignatures
import Main7A2.R40CFourCentreTerminal
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r65_C_free_single_P_margin (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hC : CNeighbours G y = ∅)
    (hp : (PNeighbours G y).card = 1)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5) :
    (1/3:ℚ) ≤ WeightedFiveSlack G y := by
  classical
  by_contra hn
  have hi := five_weighted_capacity_identity_R42 hc hy hn4
  have hq : 3*((fullNeighbours G y).card:ℚ) + 3*((GoodFiveSlots G y).card:ℚ) +
      (MidFiveSlots G y).card < 16 := by
    unfold WeightedFiveSlack at hn
    linarith
  have hN : 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card < 16 := by exact_mod_cast hq
  have hq' : 3*((fullNeighbours G y).card:ℚ) + 3*((GoodFiveSlots G y).card:ℚ) +
      (MidFiveSlots G y).card ≤ 15 := by
    exact_mod_cast (show 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
      (MidFiveSlots G y).card ≤ 15 by omega)
  have hsmall : WeightedFiveSlack G y ≤ 1/4 := by
    unfold WeightedFiveSlack
    linarith
  obtain h | ⟨hf,hg,hm,_⟩ := r64_C_free_P_small_slack hc hy hC (card_pos.mp (by omega)) hn4 hn5 hsmall
  · omega
  have hc' := r65_nonsaturated_card hc hy (by omega)
  rw [hC,card_empty] at hc'
  omega

theorem r65_single_P_five_total_margin (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1) :
    (1/3:ℚ) ≤ ∑ v ∈ FiveVertices G, WeightedFiveSlack G v := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (ActualFiveReceivers G).card by omega)
  obtain ⟨_,_,y,hy,hL⟩ := mem_filter.mp hw
  have hm : y ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w y).1 hm).1
  have h5 := all_C5_low_excess hc hS
  have hC := r62_single_P_owner_no_C hc h5 hz hp hw hy e
  have hp' : (PNeighbours G y).card = 1 := by
    have hle := card_le_card (show PNeighbours G y ⊆ ActualFiveReceivers G from filter_subset _ _)
    have hpos := card_pos.mpr (show (PNeighbours G y).Nonempty from ⟨w,mem_filter.mpr ⟨hw,e.symm⟩⟩)
    omega
  have hyF : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hy⟩
  have hsum := single_le_sum (f := WeightedFiveSlack G)
    (fun v hv => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv) hyF
  by_cases h4 : ∃ x, G.Adj y x ∧ G.degree x = 4
  · obtain ⟨x,ex,hx⟩ := h4
    have h := five_payment_tight_45_margin_R43 hc hx hy ex.symm
    unfold WeightedFiveSlack at hsum
    have hlocal : (1/2:ℚ) ≤ WeightedFiveSlack G y := by unfold WeightedFiveSlack; linarith
    change WeightedFiveSlack G y ≤ ∑ v ∈ FiveVertices G, WeightedFiveSlack G v at hsum
    linarith
  by_cases h55 : ∃ x, G.Adj y x ∧ G.degree x = 5
  · obtain ⟨x,ex,hx⟩ := h55
    have h1 := r64_two_clean_five_edge_margin hc h5 hz ex hy hx
    have h2 := r64_two_clean_five_edge_margin hc h5 hz ex.symm hx hy
    have hsub : ({y,x} : Finset V) ⊆ FiveVertices G := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _,by assumption⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := WeightedFiveSlack G) hsub
      (fun v hv _ => weighted_five_slack_nonneg hc (five_weighted_capacity_all hc) hv)
    rw [sum_pair ex.ne] at h
    linarith
  have h := r65_C_free_single_P_margin hc hy hC hp'
    (fun v ev hv => h4 ⟨v,ev,hv⟩) (fun v ev hv => h55 ⟨v,ev,hv⟩)
  linarith

theorem r65_tight45_private_four_margin (hc : SevenCritical G)
    {u v : V} (hu : G.degree u = 4) (hv : G.degree v = 5) (e : G.Adj u v)
    (hp : (PrivateFourSlots G u).Nonempty) : (1/2:ℚ) ≤ clmzCharge G u := by
  classical
  let F := fullNeighbours G u
  obtain ⟨w,hw⟩ := hp
  obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
  have hF : F.card = 3 := by
    dsimp [F]
    rw [tight_fullNeighbours_eq_erase G hc e (by omega) (by omega),
      card_erase_of_mem ((G.mem_neighborFinset u v).2 e),SimpleGraph.card_neighborFinset_eq_degree,hu]
  have hvF : v ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G u v).1 h).2
    omega
  have hnet (z : V) (hz : z ∈ F) : (1/2:ℚ) ≤ clmzNet G u z := by
    obtain ⟨euz,hz7⟩ := (mem_fullNeighbours G u z).1 hz
    have hzv : z ≠ v := by intro h; rw [h,hv] at hz7; omega
    have hs := tight_support_low_subset G hc e.symm (by omega) (by omega) euz hzv
    have hle := card_le_card hs
    rw [card_pair e.ne.symm] at hle
    have hm := (mem_lowHits G z u).2 ⟨euz.symm,by omega⟩
    have hpos := card_pos.mpr (show (lowHits G z).Nonempty from ⟨u,hm⟩)
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4),sub_zero,
      full_low_payment G hc hz7 euz.symm (.inl hu)]
    have h : (lowHits G z).card = 1 ∨ (lowHits G z).card = 2 := by omega
    rcases h with h | h <;> norm_num [h]
  have hwNet : clmzNet G u w = 1 := by
    obtain ⟨euw,hw7⟩ := (mem_fullNeighbours G u w).1 hwF
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4),sub_zero,
      full_low_payment G hc hw7 euw.symm (.inl hu),hwL]
    norm_num
  have hvNet : clmzNet G u v = 1/2 := by
    have hC : u ∉ clmzC G := by intro h; have h7 := ((mem_clmzC G u).1 h).1; omega
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4)]
    norm_num [clmzSend,e.symm,hu,hv,hC]
  have hrest : (1:ℚ) ≤ ∑ z ∈ F.erase w, clmzNet G u z := by
    have hcard : (F.erase w).card = 2 := by rw [card_erase_of_mem hwF,hF]
    calc
      _ = ∑ z ∈ F.erase w, (1/2:ℚ) := by simp [hcard]
      _ ≤ _ := sum_le_sum (fun z hz => hnet z (mem_erase.mp hz).2)
  have hsumF : ∑ z ∈ F, clmzNet G u z = clmzNet G u w + ∑ z ∈ F.erase w, clmzNet G u z := by
    have hwF' : w ∈ F := hwF
    conv_lhs => rw [← insert_erase hwF']
    rw [sum_insert (by simp)]
  have hsub : (∑ z ∈ insert v F, clmzNet G u z) ≤ ∑ z, clmzNet G u z :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => by
      unfold clmzNet
      rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4),sub_zero]
      exact clmzSend_nonneg G z u)
  rw [sum_insert hvF,hvNet,hsumF,hwNet] at hsub
  rw [clmzCharge_eq_net,hu]
  norm_num
  linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r65_C_free_single_P_margin
#print axioms Main7A2.AuditSpecial.r65_single_P_five_total_margin
#print axioms Main7A2.AuditSpecial.r65_tight45_private_four_margin
