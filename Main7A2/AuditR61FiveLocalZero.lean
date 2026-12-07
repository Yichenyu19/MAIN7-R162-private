import Main7A2.AuditR59BClosed
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Only the actual neighbourhood of the five-vertex is relevant.
No global excess or special-centre exclusion is assumed. -/
structure FiveLocalZero (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop where
  noC : ∀ w ∈ fullNeighbours G y, w ∉ clmzC G
  noP : ∀ w ∈ fullNeighbours G y, w ∉ ActualFiveReceivers G
  no4 : ∀ w, G.Adj y w → G.degree w ≠ 4
  signature : 3*(fullNeighbours G y).card + 3*(GoodFiveSlots G y).card +
    (MidFiveSlots G y).card = 12

theorem five_local_zero_of_charge (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5) (hz : clmzCharge G y = 0) :
    FiveLocalZero G y := by
  classical
  have hp := five_payment_all hc hy
  have hC : (0:ℚ) ≤ ((CNeighbours G y).card : ℚ)/8 := by positivity
  have hP : (0:ℚ) ≤ ((PNeighbours G y).card : ℚ)/2 := by positivity
  have hc0 : ((CNeighbours G y).card : ℚ) = 0 := by linarith
  have hp0 : ((PNeighbours G y).card : ℚ) = 0 := by linarith
  have hcN : (CNeighbours G y).card = 0 := by exact_mod_cast hc0
  have hpN : (PNeighbours G y).card = 0 := by exact_mod_cast hp0
  have h4 : ∀ w, G.Adj y w → G.degree w ≠ 4 := by
    intro w e h
    have hh := five_payment_tight_45_margin_R43 hc h hy e.symm
    linarith
  refine ⟨?_,?_,h4,?_⟩
  · intro w hw h
    have e := ((mem_fullNeighbours G y w).1 hw).1
    have hmem : w ∈ CNeighbours G y := mem_filter.mpr ⟨h,e⟩
    have hpos := card_pos.mpr (show (CNeighbours G y).Nonempty from ⟨w,hmem⟩)
    omega
  · intro w hw h
    have e := ((mem_fullNeighbours G y w).1 hw).1
    have hmem : w ∈ PNeighbours G y := mem_filter.mpr ⟨h,e⟩
    have hpos := card_pos.mpr (show (PNeighbours G y).Nonempty from ⟨w,hmem⟩)
    omega
  · have he := five_weighted_capacity_identity_R42 hc hy h4
    have hq : 3*((fullNeighbours G y).card : ℚ) +
        3*((GoodFiveSlots G y).card : ℚ) + ((MidFiveSlots G y).card : ℚ) = 12 := by linarith
    exact_mod_cast hq

theorem FiveLocalZero.four_types {y : V} (Z : FiveLocalZero G y)
    (hc : SevenCritical G) (hy : G.degree y = 5) :
    let f := (fullNeighbours G y).card
    let g := (GoodFiveSlots G y).card
    let m := (MidFiveSlots G y).card
    (f = 2 ∧ g = 2 ∧ m = 0) ∨ (f = 3 ∧ g = 1 ∧ m = 0) ∨
    (f = 3 ∧ g = 0 ∧ m = 3) ∨ (f = 4 ∧ g = 0 ∧ m = 0) :=
  five_weighted_capacity_eq_cases _ _ _ (five_full_count_ge_two_R41 hc hy)
    (five_good_mid_card_le y) Z.signature

theorem FiveLocalZero.no_two_full {y : V} (Z : FiveLocalZero G y)
    (hc : SevenCritical G) (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≠ 2 := by
  intro h
  obtain ⟨w,hw,hL⟩ := five_two_full_private_exists hc hy h Z.no4
  exact Z.noP w hw ((five_receiver_iff_one_on_edge hc hy hw).2 (by simp [hL]))

theorem FiveLocalZero.four_full_saturated {y : V} (Z : FiveLocalZero G y)
    (hc : SevenCritical G) (hy : G.degree y = 5)
    (hf : (fullNeighbours G y).card = 4) :
    ∀ w ∈ fullNeighbours G y, (lowHits G w).card = 4 := by
  classical
  have h := Z.signature
  have hg : (GoodFiveSlots G y).card = 0 := by omega
  have hm : (MidFiveSlots G y).card = 0 := by omega
  intro w hw
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
  have hu := full_lowHits_bound G hc h7 e.symm
  have hn2 : ¬ (lowHits G w).card ≤ 2 := by
    intro h2
    have hmem : w ∈ GoodFiveSlots G y := mem_filter.mpr ⟨hw,h2,Z.noC w hw⟩
    have hp := card_pos.mpr (show (GoodFiveSlots G y).Nonempty from ⟨w,hmem⟩)
    omega
  have hn3 : (lowHits G w).card ≠ 3 := by
    intro h3
    have hmem : w ∈ MidFiveSlots G y := mem_filter.mpr ⟨hw,h3,Z.noC w hw⟩
    have hp := card_pos.mpr (show (MidFiveSlots G y).Nonempty from ⟨w,hmem⟩)
    omega
  omega

theorem FiveLocalZero.no_two_six {x y s : V} (Z : FiveLocalZero G y)
    (hc : SevenCritical G) (R : TwoSixPaymentRoot G x y s) : False := by
  have h := five_two_six_two_small hc R
  have he : SmallFiveSupports G y = GoodFiveSlots G y := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwF,hwL⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwF,hwL,Z.noC w hwF⟩
    · intro hw
      obtain ⟨hwF,hwL,_⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hwF,hwL⟩
  rw [he] at h
  have hsig := Z.signature
  have hcount := R.count
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_local_zero_of_charge
#print axioms Main7A2.AuditSpecial.FiveLocalZero.four_types
#print axioms Main7A2.AuditSpecial.FiveLocalZero.no_two_full
#print axioms Main7A2.AuditSpecial.FiveLocalZero.four_full_saturated
#print axioms Main7A2.AuditSpecial.FiveLocalZero.no_two_six
