import Main7A2.AuditFiveCapacityPhysical
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_receiver_iff_one_on_edge (hc : SevenCritical G)
    {x w : V} (hx : G.degree x = 5) (hw : w ∈ fullNeighbours G x) :
    w ∈ ActualFiveReceivers G ↔ (lowHits G w).card = 1 := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 hw
  have hm := (mem_lowHits G w x).2 ⟨e.symm,by omega⟩
  constructor
  · intro hp
    obtain ⟨_,_,z,_,hL⟩ := mem_filter.mp hp
    rw [hL,card_singleton]
  · intro h1
    have hL : lowHits G w = {x} := by
      ext z
      rw [mem_singleton]
      constructor
      · intro hz
        exact card_le_one.mp (by omega : (lowHits G w).card ≤ 1) z hz x hm
      · intro h
        subst z
        exact hm
    exact mem_filter.mpr ⟨mem_univ _,h7,x,hx,hL⟩

theorem adjusted_full_exact_R42 (hc : SevenCritical G)
    {x w : V} (hx : G.degree x = 5) (hw : w ∈ fullNeighbours G x) :
    FiveAdjusted G x w =
      if w ∈ clmzC G then 1/4 else
      if (lowHits G w).card ≤ 2 then 1/2 else
      if (lowHits G w).card = 3 then 1/3 else 1/4 := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 hw
  have hm := (mem_lowHits G w x).2 ⟨e.symm,by omega⟩
  have hp := card_pos.mpr (show (lowHits G w).Nonempty from ⟨x,hm⟩)
  have hcap := full_lowHits_bound G hc h7 e.symm
  have hP := five_receiver_iff_one_on_edge hc hx hw
  unfold FiveAdjusted clmzNet
  rw [five_to_full_payment G hx h7 e,
    full_low_payment G hc h7 e.symm (Or.inr hx)]
  simp only [CNeighbours,PNeighbours,mem_filter,e,and_true,hP]
  by_cases hC : w ∈ clmzC G
  · obtain ⟨_,u,v,huv,ewu,hu,ewv,hv⟩ := (mem_clmzC G w).1 hC
    have hpair := special_lowHits_pair hc ewu.symm hu h7 hv huv.symm ewv
    have h2 : (lowHits G w).card = 2 := by rw [hpair,card_pair huv]
    norm_num [hC,h2]
  · have hcases : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 ∨
        (lowHits G w).card = 3 ∨ (lowHits G w).card = 4 := by omega
    rcases hcases with h | h | h | h <;> norm_num [hC,h]

theorem adjusted_nonfull_zero_R42 (hc : SevenCritical G)
    {x w : V} (hx : G.degree x = 5)
    (h4 : ∀ v, G.Adj x v → G.degree v ≠ 4)
    (hw : w ∉ fullNeighbours G x) : FiveAdjusted G x w = 0 := by
  classical
  rw [adjusted_outside_full hw]
  unfold clmzNet
  by_cases e : G.Adj x w
  · have hsum := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le w
    have h7 : G.degree w ≠ 7 := fun h => hw ((mem_fullNeighbours G x w).2 ⟨e,h⟩)
    have h4' := h4 w e
    have hxC : x ∉ clmzC G := by intro h; have h' := ((mem_clmzC G x).1 h).1; omega
    have hwC : w ∉ clmzC G := fun h => h7 ((mem_clmzC G w).1 h).1
    have hc56 : G.degree w = 5 ∨ G.degree w = 6 := by omega
    rcases hc56 with h | h <;> norm_num [clmzSend,e,e.symm,hx,h,hxC,hwC]
  · have e' : ¬ G.Adj w x := fun h => e h.symm
    simp [clmzSend,e,e']

def GoodFiveSlots (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (fullNeighbours G x).filter (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)
def MidFiveSlots (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (fullNeighbours G x).filter (fun w => (lowHits G w).card = 3 ∧ w ∉ clmzC G)

theorem five_weighted_capacity_identity_R42 (hc : SevenCritical G)
    {x : V} (hx : G.degree x = 5)
    (h4 : ∀ v, G.Adj x v → G.degree v ≠ 4) :
    clmzCharge G x - (CNeighbours G x).card / (8:ℚ) -
      (PNeighbours G x).card / (2:ℚ) =
      -1 + (fullNeighbours G x).card / (4:ℚ) +
      (GoodFiveSlots G x).card / (4:ℚ) +
      (MidFiveSlots G x).card / (12:ℚ) := by
  classical
  have hrow (w : V) : FiveAdjusted G x w =
      (if w ∈ fullNeighbours G x then (1:ℚ)/4 else 0) +
      (if w ∈ GoodFiveSlots G x then (1:ℚ)/4 else 0) +
      (if w ∈ MidFiveSlots G x then (1:ℚ)/12 else 0) := by
    by_cases hw : w ∈ fullNeighbours G x
    · rw [adjusted_full_exact_R42 hc hx hw]
      by_cases hC : w ∈ clmzC G
      · norm_num [GoodFiveSlots,MidFiveSlots,hw,hC]
      · by_cases h2 : (lowHits G w).card ≤ 2
        · have h3 : (lowHits G w).card ≠ 3 := by omega
          norm_num [GoodFiveSlots,MidFiveSlots,hw,hC,h2,h3]
        · by_cases h3 : (lowHits G w).card = 3 <;>
            norm_num [GoodFiveSlots,MidFiveSlots,hw,hC,h2,h3]
    · rw [adjusted_nonfull_zero_R42 hc hx h4 hw]
      simp [GoodFiveSlots,MidFiveSlots,hw]
  rw [five_adjusted_charge_identity hx]
  simp_rw [hrow,sum_add_distrib]
  have hsum (S : Finset V) (q : ℚ) :
      (∑ w, if w ∈ S then q else 0) = (S.card : ℚ)*q := by
    rw [← sum_filter]
    have he : univ.filter (fun w => w ∈ S) = S := by ext w; simp
    rw [he]
    simp [nsmul_eq_mul]
  rw [hsum,hsum,hsum]
  ring

theorem five_payment_of_weighted_capacity_R42 (hc : SevenCritical G)
    {x : V} (hx : G.degree x = 5)
    (h4 : ∀ v, G.Adj x v → G.degree v ≠ 4)
    (hcount : 12 ≤ 3*(fullNeighbours G x).card +
        3*(GoodFiveSlots G x).card + (MidFiveSlots G x).card) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
      clmzCharge G x := by
  have hq : (12:ℚ) ≤ 3*((fullNeighbours G x).card:ℚ) +
      3*((GoodFiveSlots G x).card:ℚ) + ((MidFiveSlots G x).card:ℚ) := by
    exact_mod_cast hcount
  have h := five_weighted_capacity_identity_R42 hc hx h4
  linarith
end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.five_receiver_iff_one_on_edge
#print axioms Main7A2.AuditSpecial.adjusted_full_exact_R42
#print axioms Main7A2.AuditSpecial.adjusted_nonfull_zero_R42
#print axioms Main7A2.AuditSpecial.five_weighted_capacity_identity_R42
#print axioms Main7A2.AuditSpecial.five_payment_of_weighted_capacity_R42
