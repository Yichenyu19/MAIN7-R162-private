import Main7A2.CLMZCharge

open Main7 Finset
open scoped BigOperators

namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem clmzSend_low_zero {v w : V} (hv : G.degree v ≤ 4) :
    clmzSend G v w = 0 := by
  classical
  have h5 : G.degree v ≠ 5 := by omega
  have h6 : G.degree v ≠ 6 := by omega
  have h7 : G.degree v ≠ 7 := by omega
  by_cases e : G.Adj v w <;> simp [clmzSend,e,h5,h6,h7]

theorem clmzSend_to_two (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) (v : V) :
    clmzSend G v x = if G.Adj v x then 2 else 0 := by
  classical
  by_cases e : G.Adj v x
  · simpa [e] using parent_send_exact G hc hx e.symm x
  · simp [clmzSend,e]

theorem clmzSend_to_three (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 3) (v : V) :
    clmzSend G v x = if G.Adj v x then 1 else 0 := by
  classical
  by_cases e : G.Adj v x
  · obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
    have hsum := φ.adj_degree_sum_ge e hc.no_seven_colour
    have hmax := hc.max_degree_le v
    have hdeg : G.degree v = 6 ∨ G.degree v = 7 := by omega
    have hl : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e,by omega⟩
    have hpos := Finset.card_pos.mpr (show (lowHits G v).Nonempty from ⟨x,hl⟩)
    have hne : (lowHits G v).card ≠ 0 := by omega
    rcases hdeg with h | h <;> simp [clmzSend,e,h,hx,hne]
  · simp [clmzSend,e]

theorem sum_adj_indicator (v : V) (c : ℚ) :
    (∑ w : V, if G.Adj v w then c else 0) = (G.degree v : ℚ) * c := by
  classical
  rw [← Finset.sum_filter]
  have h : (univ.filter (G.Adj v)) = G.neighborFinset v := by
    ext w
    simp [G.mem_neighborFinset]
  rw [h,Finset.sum_const,nsmul_eq_mul,SimpleGraph.card_neighborFinset_eq_degree]

theorem clmzCharge_two_zero (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 2) : clmzCharge G x = 0 := by
  classical
  have hsend : ∑ w, clmzSend G x w = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    exact clmzSend_low_zero G (by omega)
  have hrecv : (∑ w, clmzSend G w x) = 4 := by
    simp_rw [clmzSend_to_two G hc hx]
    have h : (∑ w : V, if G.Adj w x then (2 : ℚ) else 0) =
        ∑ w : V, if G.Adj x w then (2 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases e : G.Adj w x
      · simp [e,e.symm]
      · have hne : ¬ G.Adj x w := fun h => e h.symm
        simp [e,hne]
    rw [h,sum_adj_indicator,hx]
    norm_num
  unfold clmzCharge
  rw [hx,hsend,hrecv]
  norm_num

theorem clmzCharge_three_zero (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 3) : clmzCharge G x = 0 := by
  classical
  have hsend : ∑ w, clmzSend G x w = 0 := by
    apply Finset.sum_eq_zero
    intro w _
    exact clmzSend_low_zero G (by omega)
  have hrecv : (∑ w, clmzSend G w x) = 3 := by
    simp_rw [clmzSend_to_three G hc hx]
    have h : (∑ w : V, if G.Adj w x then (1 : ℚ) else 0) =
        ∑ w : V, if G.Adj x w then (1 : ℚ) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases e : G.Adj w x
      · simp [e,e.symm]
      · have hne : ¬ G.Adj x w := fun h => e h.symm
        simp [e,hne]
    rw [h,sum_adj_indicator,hx]
    norm_num
  unfold clmzCharge
  rw [hx,hsend,hrecv]
  norm_num

/-- Every six-vertex outside B pays nothing and has nonnegative charge. -/
theorem clmzCharge_six_not_B_nonneg {v : V}
    (hv : G.degree v = 6) (hB : v ∉ clmzB G) :
    0 ≤ clmzCharge G v := by
  classical
  have hs : ∀ w, clmzSend G v w = 0 := by
    intro w
    by_cases e : G.Adj v w
    · have h3 : G.degree w ≠ 3 := by
        intro h
        exact hB ((mem_clmzB G v).2 ⟨hv,w,e,h⟩)
      simp [clmzSend,e,hv,h3]
    · simp [clmzSend,e]
  unfold clmzCharge
  simp only [hv,hs,Finset.sum_const_zero]
  norm_num
  exact Finset.sum_nonneg (fun w _ => clmzSend_nonneg G w v)

end Main7A2
