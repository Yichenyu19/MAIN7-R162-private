import Main7A2.AuditR65SinglePMargin
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the four-centre single-P terminal every clean slot is
already reserved by cubic supports; no clean--six incidence remains. -/
theorem r65_four_single_P_no_six_clean (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) (hk : (clmzC G).card = 4)
    (hg : (degreeClass G 3).card = 4) (hp : (ActualFiveReceivers G).card = 1)
    {s : V} (hs : G.degree s = 6) :
    neighboursIn G (ActualClean G) s ≤ 0 := by
  classical
  have hb := r40c_two_clean_deficit_reserved G hc hS hC hz {s}
    (by intro w hw; have he := mem_singleton.mp hw; subst w; exact hs)
  unfold edgesBetween at hb
  rw [sum_singleton] at hb
  have hd := card_le_card (show DeficientCubicSupports G ⊆ privateCubicSupports G from filter_subset _ _)
  have hl := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  omega

theorem r65_four_single_P_private_four_small (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) (hk : (clmzC G).card = 4)
    (hp : (ActualFiveReceivers G).card = 1)
    {v : V} (hv : G.degree v = 4) (hpriv : (PrivateFourSlots G v).Nonempty) :
    (∀ x, G.Adj v x → G.degree x ≠ 5) ∧ (fullNeighbours G v).card = 2 := by
  classical
  have hb := r40c_joint_quartic_five_slack G hc hS hC hz
  rw [hk,hp] at hb
  norm_num at hb
  have hf := r65_single_P_five_total_margin hc hS hz hp
  have hs := single_le_sum (f := clmzCharge G)
    (fun w hw => four_charge_nonneg hc ((mem_degreeClass G w 4).1 hw))
    ((mem_degreeClass G v 4).2 hv)
  have hq : clmzCharge G v ≤ 1/6 := by linarith
  have hn5 : ∀ x, G.Adj v x → G.degree x ≠ 5 := by
    intro x e hx
    have h := r65_tight45_private_four_margin hc hv hx e hpriv
    linarith
  exact ⟨hn5,(r40c_small_private_four_two_full G hc hv hn5 hpriv (by linarith)).1⟩

theorem r65_four_single_P_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) (hk : (clmzC G).card = 4)
    (hg : (degreeClass G 3).card = 4) (hp : (ActualFiveReceivers G).card = 1) : False := by
  classical
  obtain ⟨w,hw⟩ := r40c_two_clean_requires_private_four G hc hS hC hz
  obtain ⟨_,hw7,v,hv,hL⟩ := mem_filter.mp hw
  have hm : v ∈ lowHits G w := by rw [hL]; simp
  have evw := ((mem_lowHits G w v).1 hm).1.symm
  have hpriv : (PrivateFourSlots G v).Nonempty :=
    ⟨w,mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨evw,hw7⟩,by rw [hL,card_singleton]⟩⟩
  obtain ⟨hn5,hf⟩ := r65_four_single_P_private_four_small hc hS hC hz hk hp hv hpriv
  obtain ⟨s,hsN,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv,hf]; decide)
  have e := (G.mem_neighborFinset v s).1 hsN
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le s
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs5 := hn5 s e
  have hs : G.degree s = 6 := by omega
  have hpos := r39c_two_full_quartic_six_has_clean G hc hv hs e hf
  have hzero := r65_four_single_P_no_six_clean hc hS hC hz hk hg hp hs
  omega

theorem r65_C5_only_double_P (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    (ActualClean G).card = 2 ∧ (clmzC G).card = 4 ∧
      (degreeClass G 3).card = 4 ∧ (ActualFiveReceivers G).card = 2 := by
  obtain ⟨hz,hk,hg,hp⟩ := r40c_C5_four_centre_terminal G hc hS hC
  exact ⟨hz,hk,hg,hp.resolve_left (r65_four_single_P_impossible hc hS hC hz hk hg)⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r65_four_single_P_no_six_clean
#print axioms Main7A2.AuditSpecial.r65_four_single_P_private_four_small
#print axioms Main7A2.AuditSpecial.r65_four_single_P_impossible
#print axioms Main7A2.AuditSpecial.r65_C5_only_double_P
