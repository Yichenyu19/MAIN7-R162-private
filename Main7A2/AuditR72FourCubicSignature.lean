import Main7A2.AuditR71CubicFourBound
import Main7A2.R47CNoFivePUnique
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Mixed region: any actual five-vertex forces every quartic
to be all-full. No external 4--6 good-neighbour premise. -/
theorem r72_mixed_quartic_all_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y v : V} (hy : G.degree y = 5)
    (hv : G.degree v = 4) : (fullNeighbours G v).card = 4 := by
  classical
  have hsub : fullNeighbours G v ⊆ G.neighborFinset v := by
    intro w hw
    exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
  have hmax := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv] at hmax
  by_contra hn
  obtain ⟨s,hsN,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
  have e := (G.mem_neighborFinset v s).1 hsN
  have hsum := critical_adj_degree_sum G hc e
  have hsmax := hc.max_degree_le s
  have hs5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
  have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs6 : G.degree s = 6 := by omega
  have hP := r47c_six_private_clean_lower G hc hv hs6 e
  have hpmax : (PrivateFourSlots G v).card ≤ (fullNeighbours G v).card := card_filter_le _ _
  have hzmax := r43c_ordinary_five_clean_le_one G hc hS hy
  have hz' : ((ActualClean G).filter (G.Adj s)).card ≤ (ActualClean G).card := card_filter_le _ _
  have hz : (ActualClean G).card = 1 := by omega
  have hf : (fullNeighbours G v).card = 3 := by omega
  have hp : (PrivateFourSlots G v).card = 3 := by omega
  have hid := four_weighted_capacity_identity hc hv
    (fun u eu hu => r44c_no_tight45 G hc hS hv hu eu)
  rw [hf,hp] at hid
  have hH : (0:ℚ) ≤ (HalfFourSlots G v).card := by positivity
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz] at hb
  norm_num at hb
  have h4 := single_le_sum (f := clmzCharge G)
    (fun u _ => r68_ordinary_nonneg hc hS u) ((mem_degreeClass G v 4).2 hv)
  have h5 := single_le_sum (f := clmzCharge G)
    (fun u _ => r68_ordinary_nonneg hc hS u)
    (show y ∈ FiveVertices G from mem_filter.mpr ⟨mem_univ _,hy⟩)
  have hpos := five_charge_strict_positive hc hy
  linarith

/-- The odd-receiver obstruction is genuinely a parity statement,
not limited to the three-receiver signature. -/
theorem r72_odd_receivers_extra (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card % 2 = 1) :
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
  rw [sum_congr rfl h] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hq : (FiveVertices G).card * 2 = (ActualFiveReceivers G).card := by exact_mod_cast hs
  omega

theorem r72_one_clean_one_receiver_no_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 1)
    (hp : (ActualFiveReceivers G).card = 1)
    {w v : V} (hw : G.degree w = 7) (hv : G.degree v = 4) :
    lowHits G w ≠ {v} := by
  classical
  intro hL
  have hvL : v ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w v).1 hvL).1.symm
  have hwP : w ∈ PrivateFourSlots G v :=
    mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw⟩,by rw [hL,card_singleton]⟩
  obtain ⟨y,hy⟩ := r72_odd_receivers_extra hc hS (by omega)
  obtain ⟨hyF,hyne⟩ := mem_filter.mp hy
  have hy5 := (mem_filter.mp hyF).2
  have hm := r71_all_full_private_four_margin hc hS hv
    (r72_mixed_quartic_all_full hc hS hy5 hv) ⟨w,hwP⟩
  have hsl := r68_non_two_full_five_slack hc (r67_C_empty_low_excess hc hS) hy5 hyne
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

theorem r72_no_five_cubic_le_three (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hF : FiveVertices G = ∅) :
    (degreeClass G 3).card ≤ 3 := by
  classical
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,v,hv,_⟩ := mem_filter.mp hw
    have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [hF] at hm
    simp at hm
  have hr := r68_ordinary_cubic_receiver_count hc hS
  rw [hP,card_empty] at hr
  have hzmax := r43c_ordinary_clean_le_two G hc hS
  by_contra hn
  have hz : (ActualClean G).card = 2 := by omega
  obtain ⟨v,hv | hv⟩ := r68_low_excess_has_four_or_five hc hS
  · have hf := (r46c_two_clean_only_H G hc hS hF hz hv).1
    have hm : v ∈ TwoSixQuartics G := mem_filter.mpr ⟨(mem_degreeClass G v 4).2 hv,hf⟩
    have hpos := card_pos.mpr (show (TwoSixQuartics G).Nonempty from ⟨v,hm⟩)
    have h := r47c_no_five_clean_joint G hc hS hF
    omega
  · have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [hF] at hm
    simp at hm

theorem r72_four_cubic_receiver_signature (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4) :
    (ActualClean G).card = 0 ∧
      ((ActualFiveReceivers G).card = 2 ∨ (ActualFiveReceivers G).card = 4) := by
  classical
  have hb := r43c_ordinary_private_five_budget G hc hS
  have hr := r68_ordinary_cubic_receiver_count hc hS
  have hz : (ActualClean G).card ≠ 2 := by
    intro hz
    have hF : FiveVertices G = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have h := r43c_ordinary_five_clean_le_one G hc hS (mem_filter.mp hv).2
      omega
    have h := r72_no_five_cubic_le_three hc hS hF
    omega
  have h03 : ¬ ((ActualClean G).card = 0 ∧ (ActualFiveReceivers G).card = 3) := by
    rintro ⟨hz,hp⟩
    have h := r71_double_receiver_budget hc hS
      (fun _ _ hw hv => r71_three_receivers_no_private_four hc hS hz hp hw hv)
    omega
  have h12 : ¬ ((ActualClean G).card = 1 ∧ (ActualFiveReceivers G).card = 2) := by
    rintro ⟨hz,hp⟩
    have h := r71_double_receiver_budget hc hS
      (fun _ _ hw hv => r71_one_clean_two_receivers_no_private_four hc hS hz hp hw hv)
    omega
  have h11 : ¬ ((ActualClean G).card = 1 ∧ (ActualFiveReceivers G).card = 1) := by
    rintro ⟨hz,hp⟩
    have h := r71_double_receiver_budget hc hS
      (fun _ _ hw hv => r72_one_clean_one_receiver_no_private_four hc hS hz hp hw hv)
    omega
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r72_mixed_quartic_all_full
#print axioms Main7A2.AuditSpecial.r72_odd_receivers_extra
#print axioms Main7A2.AuditSpecial.r72_one_clean_one_receiver_no_private_four
#print axioms Main7A2.AuditSpecial.r72_no_five_cubic_le_three
#print axioms Main7A2.AuditSpecial.r72_four_cubic_receiver_signature
