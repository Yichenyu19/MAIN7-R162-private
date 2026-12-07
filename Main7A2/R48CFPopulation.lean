import Main7A2.R48CPPool
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r48c_unique_quartic_private (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {v : V} (hv : G.degree v = 4)
    (hQ : degreeClass G 4 = {v}) :
    PrivateFourSlots G v = fullNeighbours G v := by
  classical
  apply Subset.antisymm (filter_subset _ _)
  intro w hw
  have h7 := ((mem_fullNeighbours G v w).1 hw).2
  have evw := ((mem_fullNeighbours G v w).1 hw).1
  have hL : lowHits G w = {v} := by
    apply Subset.antisymm
    · intro u hu
      obtain ⟨ewu,hu5⟩ := (mem_lowHits G w u).1 hu
      have hmin := (r43c_ordinary_gateway G hc hS).2.2.2.1 u
      have hn5 : G.degree u ≠ 5 := by
        intro he
        have hmem : u ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,he⟩
        rw [hF] at hmem
        simp at hmem
      have hn3 : G.degree u ≠ 3 := by
        intro he
        have huv : u ≠ v := by intro h; rw [h,hv] at he; omega
        have hm : w ∈ clmzC G := (mem_clmzC G w).2
          ⟨h7,u,v,huv,ewu,he,evw.symm,by omega⟩
        rw [r67_C_empty_low_excess hc hS] at hm
        simp at hm
      have hu4 : G.degree u = 4 := by omega
      have hm := (mem_degreeClass G u 4).2 hu4
      rw [hQ] at hm
      exact hm
    · exact singleton_subset_iff.mpr ((mem_lowHits G w v).2 ⟨evw.symm,by omega⟩)
  exact mem_filter.mpr ⟨hw,by rw [hL,card_singleton]⟩

/-- If every quartic is all-full, the remaining low population
consists of one or two quartics, with no clean or cubic vertices. -/
theorem r48c_F_terminal (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4) :
    1 ≤ (degreeClass G 4).card ∧ (degreeClass G 4).card ≤ 2 ∧
      ActualClean G = ∅ ∧ degreeClass G 3 = ∅ := by
  classical
  obtain ⟨hn,_,_⟩ := r43c_no_five_terminal G hc hS hF
  have hpos := card_pos.mpr hn
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hF,sum_empty,add_zero] at hb
  have hm (v : V) (hv : v ∈ degreeClass G 4) : (1:ℚ) ≤ clmzCharge G v :=
    r46c_no_five_all_full_margin G hc hS hF ((mem_degreeClass G v 4).1 hv)
      (hall v ((mem_degreeClass G v 4).1 hv))
  have hs := sum_le_sum (s := degreeClass G 4) hm
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  have hq : ((ActualClean G).card:ℚ) + (degreeClass G 4).card ≤ 2 := by linarith
  have hN : (ActualClean G).card + (degreeClass G 4).card ≤ 2 := by exact_mod_cast hq
  have hz : (ActualClean G).card = 0 := by
    by_contra h
    have hQ : (degreeClass G 4).card = 1 := by omega
    obtain ⟨v,hv⟩ := card_eq_one.mp hQ
    have hv4 : G.degree v = 4 := (mem_degreeClass G v 4).1 (by rw [hv]; simp)
    have hf := hall v hv4
    have hp := r48c_unique_quartic_private G hc hS hF hv4 hv
    have he := r45c_no_five_four_exact_charge G hc hS hF hv4
    rw [hp,hf] at he
    have hμ : clmzCharge G v = 2 := by linarith
    rw [hv,sum_singleton,hμ] at hb
    have hh : ((ActualClean G).card:ℚ) ≤ 0 := by linarith
    have hZ : (ActualClean G).card ≤ 0 := by exact_mod_cast hh
    omega
  have hrecv := r47c_no_five_clean_joint G hc hS hF
  rw [hz] at hrecv
  exact ⟨by omega,by omega,card_eq_zero.mp hz,card_eq_zero.mp (by omega)⟩

end Main7A2
#print axioms Main7A2.r48c_unique_quartic_private
#print axioms Main7A2.r48c_F_terminal
