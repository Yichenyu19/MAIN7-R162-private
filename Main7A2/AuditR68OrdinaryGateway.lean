import Main7A2.AuditR67C5Closed
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Ordinary region: all actual CLMZ charges are nonnegative, and
their total is at most two. No charge contracts remain. -/
theorem r68_ordinary_nonneg (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ∀ v, 0 ≤ clmzCharge G v := by
  intro v
  rw [← balanced_eq_original_no_C (r67_C_empty_low_excess hc hS) v]
  exact balanced_charge_all_nonneg hc v

theorem r68_ordinary_clean_ge_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : v ∈ ActualClean G) : 1 ≤ clmzCharge G v := by
  obtain ⟨_,h7,hL⟩ := mem_filter.mp hv
  exact clean_charge_ge_one h7 hL (fun w _ => by
    simp [no_parents_low_excess hc hS,no_B_at_low_excess hc hS,r67_C_empty_low_excess hc hS])

theorem r68_ordinary_min_degree (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ∀ v, 3 ≤ G.degree v := by
  have h := hS
  rw [defectSum_eq] at h
  unfold edgeCount vertexCount at h
  intro v
  have h2 := critical_min_degree_two G hc v
  have hn := no_two_at_low_excess hc (by omega) v
  omega

theorem r68_cubic_neighbours_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 3) (e : G.Adj x y) : G.degree y = 7 := by
  have h := critical_adj_degree_sum G hc e
  have hm := hc.max_degree_le y
  have hn : G.degree y ≠ 6 := by
    intro h6
    have hb := (mem_clmzB G y).2 ⟨h6,x,e.symm,hx⟩
    rw [no_B_at_low_excess hc hS] at hb
    simp at hb
  omega

theorem r68_cubic_neighbour_private (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 3) (e : G.Adj x y) :
    lowHits G y = {x} := by
  classical
  have h7 := r68_cubic_neighbours_full hc hS hx e
  ext w
  rw [mem_lowHits,mem_singleton]
  constructor
  · rintro ⟨eyw,hw⟩
    by_contra hn
    have hm := (mem_clmzC G y).2 ⟨h7,x,w,Ne.symm hn,e.symm,hx,eyw,hw⟩
    rw [r67_C_empty_low_excess hc hS] at hm
    simp at hm
  · rintro rfl
    exact ⟨e.symm,by omega⟩

/-- Unconditional MAIN7 in the entire pure 3/6/7 degree region,
by actual special-centre exclusion and the earlier receiver theorem. -/
theorem r68_pure_cubic_edge_bound (hc : SevenCritical G)
    (hd : ∀ v, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply edge_bound_of_defect_ge_four G
  by_contra hn
  obtain ⟨k,hk⟩ := defectSum_even G
  have hS : defectSum G ≤ 2 := by omega
  exact pure_cubic_of_no_special hc hd hS
    (fun x y hx hy e => by have h := r68_cubic_neighbours_full hc hS hx e; omega)
    (fun x z y hx hz hy hn ex ez => by
      have h := r68_cubic_neighbour_private hc hS hx ex
      have hm := (mem_lowHits G y z).2 ⟨ez.symm,by omega⟩
      rw [h,mem_singleton] at hm
      exact hn hm.symm)

theorem r68_low_excess_has_four_or_five (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ∃ v, G.degree v = 4 ∨ G.degree v = 5 := by
  by_contra hn
  push Not at hn
  have hd (v : V) : G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7 := by
    have hmin := r68_ordinary_min_degree hc hS v
    have hmax := hc.max_degree_le v
    obtain ⟨h4,h5⟩ := hn v
    omega
  have h := r68_pure_cubic_edge_bound hc hd
  have hh := defectSum_eq G
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r68_ordinary_nonneg
#print axioms Main7A2.AuditSpecial.r68_ordinary_clean_ge_one
#print axioms Main7A2.AuditSpecial.r68_ordinary_min_degree
#print axioms Main7A2.AuditSpecial.r68_cubic_neighbours_full
#print axioms Main7A2.AuditSpecial.r68_cubic_neighbour_private
#print axioms Main7A2.AuditSpecial.r68_pure_cubic_edge_bound
#print axioms Main7A2.AuditSpecial.r68_low_excess_has_four_or_five
