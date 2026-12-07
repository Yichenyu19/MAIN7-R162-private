import Main7A2.AuditFiveExactCapacity
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_payment_tight_45_margin_R43 (hc : SevenCritical G)
    {u x : V} (hu : G.degree u = 4) (hx : G.degree x = 5) (e : G.Adj u x) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) + 1/2 ≤
      clmzCharge G x := by
  classical
  let F := fullNeighbours G x
  have hF : F.card = 4 := by
    dsimp [F]
    rw [tight_fullNeighbours_eq_erase G hc e.symm (by omega) (by omega),
      card_erase_of_mem ((G.mem_neighborFinset x u).2 e.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hsumF : (2:ℚ) ≤ ∑ w ∈ F, FiveAdjusted G x w := by
    have h := sum_le_sum (s := F) (fun w hw => by
      obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G x w).1 hw
      have hwu : w ≠ u := by intro h; rw [h,hu] at hw7; omega
      have hs := tight_support_low_subset G hc e (by omega) (by omega) ew hwu
      have hle := card_le_card hs
      have hc2 : ({u,x} : Finset V).card = 2 := by simp [e.ne]
      rw [hc2] at hle
      exact adjusted_full_ge_half hc hx hw hle (tight_45_support_no_C G hc hu hx e hw))
    norm_num [hF] at h
    exact h
  have huF : u ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G x u).1 h).2
    omega
  have huC : u ∉ clmzC G := by intro h; have h7 := ((mem_clmzC G u).1 h).1; omega
  have hU : FiveAdjusted G x u = -(1/2:ℚ) := by
    rw [adjusted_outside_full huF]
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4)]
    norm_num [clmzSend,e.symm,hx,hu,huC]
  have hsub : (∑ w ∈ insert u F, FiveAdjusted G x w) ≤ ∑ w, FiveAdjusted G x w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hw
    have hwu : w ≠ u := fun h => hw (by simp [h])
    have hwF : w ∉ F := fun h => hw (mem_insert_of_mem h)
    have hn : ¬ G.Adj x w := fun h => hwF ((mem_fullNeighbours G x w).2
      ⟨h,tight_other_neighbours_full G hc e.symm (by omega) h hwu⟩)
    rw [adjusted_outside_full hwF]
    unfold clmzNet
    have hn' : ¬ G.Adj w x := fun h => hn h.symm
    simp [clmzSend,hn,hn']
  rw [sum_insert huF,hU] at hsub
  have hI := five_adjusted_charge_identity hx
  linarith


def FiveWeightedCapacity (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x, G.degree x = 5 → (∀ w, G.Adj x w → G.degree w ≠ 4) →
    12 ≤ 3*(fullNeighbours G x).card + 3*(GoodFiveSlots G x).card +
      (MidFiveSlots G x).card

theorem local_five_payment_weighted (hc : SevenCritical G)
    (hgood : FiveWeightedCapacity G) {x : V} (hx : G.degree x = 5) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
      clmzCharge G x := by
  classical
  by_cases h4 : ∃ u, G.Adj u x ∧ G.degree u = 4
  · obtain ⟨u,e,hu⟩ := h4
    exact five_payment_tight_45 hc hu hx e
  · have hn : ∀ w, G.Adj x w → G.degree w ≠ 4 := by
      intro w e h
      exact h4 ⟨w,e.symm,h⟩
    exact five_payment_of_weighted_capacity_R42 hc hx hn (hgood x hx hn)

theorem aggregate_five_payment_weighted (hc : SevenCritical G) (h5 : AllC5 G)
    (hgood : FiveWeightedCapacity G) :
    ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ FiveVertices G, clmzCharge G v :=
  aggregate_five_payment hc h5 (fun _ hx => local_five_payment_weighted hc hgood hx)

theorem five_weighted_capacity_eq_cases (f g m : ℕ)
    (hf : 2 ≤ f) (hgm : g + m ≤ f) (he : 3*f + 3*g + m = 12) :
    (f = 2 ∧ g = 2 ∧ m = 0) ∨
    (f = 3 ∧ g = 1 ∧ m = 0) ∨
    (f = 3 ∧ g = 0 ∧ m = 3) ∨
    (f = 4 ∧ g = 0 ∧ m = 0) := by omega

theorem five_weighted_capacity_iff_cases (f g m : ℕ)
    (hf : 2 ≤ f) (hgm : g + m ≤ f) :
    12 ≤ 3*f + 3*g + m ↔
      4 ≤ f ∨ (f = 3 ∧ (1 ≤ g ∨ m = 3)) ∨ (f = 2 ∧ g = 2) := by omega

theorem five_good_mid_card_le (x : V) :
    (GoodFiveSlots G x).card + (MidFiveSlots G x).card ≤ (fullNeighbours G x).card := by
  classical
  have hd : Disjoint (GoodFiveSlots G x) (MidFiveSlots G x) := by
    apply disjoint_left.mpr
    intro w hw hm
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hm).2.1
    omega
  have hs : GoodFiveSlots G x ∪ MidFiveSlots G x ⊆ fullNeighbours G x :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card hs
  rwa [card_union_of_disjoint hd] at h

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.five_payment_tight_45_margin_R43
#print axioms Main7A2.AuditSpecial.local_five_payment_weighted
#print axioms Main7A2.AuditSpecial.aggregate_five_payment_weighted
#print axioms Main7A2.AuditSpecial.five_weighted_capacity_eq_cases
#print axioms Main7A2.AuditSpecial.five_weighted_capacity_iff_cases
#print axioms Main7A2.AuditSpecial.five_good_mid_card_le
