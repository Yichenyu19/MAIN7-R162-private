import Main7A2.AuditR97OrdinaryExactBudget
import Main7A2.AuditR97DoubleQuarticBound
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r98_small_five_support_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (ha : (FiveVertices G).card ≤ 2) {w : V} (hw : G.degree w = 7) :
    (lowHits G w).card ≤ 2 := by
  classical
  by_contra hn
  have hsub : lowHits G w ⊆ FiveVertices G := by
    intro v hv
    obtain ⟨e,h5⟩ := (mem_lowHits G w v).1 hv
    have hmin := r68_ordinary_min_degree hc hS v
    have h3 : G.degree v ≠ 3 := by
      intro h
      have hh := r68_cubic_neighbour_private hc hS h e.symm
      rw [hh,card_singleton] at hn
      omega
    have h4 : G.degree v ≠ 4 := by
      intro h
      exact hn (r95_quartic_Q3_closed hc hS h ((mem_fullNeighbours G v w).2 ⟨e.symm,hw⟩))
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hh := card_le_card hsub
  omega

theorem r98_small_five_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (ha : (FiveVertices G).card ≤ 2) {v : V} (hv : G.degree v = 5) :
    clmzCharge G v = -1 + ((fullNeighbours G v).card:ℚ)/2 +
      ((PNeighbours G v).card:ℚ)/2 := by
  classical
  have hG : GoodFiveSlots G v = fullNeighbours G v := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨hw,r98_small_five_support_bound hc hS ha
      ((mem_fullNeighbours G v w).1 hw).2,by simp [r67_C_empty_low_excess hc hS]⟩
  have hM : MidFiveSlots G v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := r98_small_five_support_bound hc hS ha ((mem_fullNeighbours G v w).1 (mem_filter.mp hw).1).2
    have hh := (mem_filter.mp hw).2.1
    omega
  have h := r43c_ordinary_five_identity hc hS hv
    (fun w e h => r44c_no_tight45 G hc hS h hv e.symm)
  rw [hG,hM,card_empty] at h
  norm_num at h
  linarith

theorem r98_small_five_half_margin (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (ha : (FiveVertices G).card ≤ 2) {v : V} (hv : G.degree v = 5) :
    (1/2:ℚ) ≤ clmzCharge G v := by
  have h := r98_small_five_charge hc hS ha hv
  have hq := r94_five_quarter hc hS hv
  have hN : 3 ≤ (fullNeighbours G v).card + (PNeighbours G v).card := by
    by_contra hn
    have hh : ((fullNeighbours G v).card:ℚ) + (PNeighbours G v).card ≤ 2 := by
      exact_mod_cast (show (fullNeighbours G v).card + (PNeighbours G v).card ≤ 2 by omega)
    linarith
  have hh : (3:ℚ) ≤ (fullNeighbours G v).card + (PNeighbours G v).card := by exact_mod_cast hN
  linarith

/-- The half-unit case has exactly one five-owner, three full
supports, no private five support, and two six-neighbours. -/
theorem r98_half_sigma_single (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hσ : (∑ v ∈ FiveVertices G, clmzCharge G v) = 1/2) :
    ∃ x, FiveVertices G = {x} ∧ G.degree x = 5 ∧
      (fullNeighbours G x).card = 3 ∧ PNeighbours G x = ∅ ∧
      ((G.neighborFinset x).filter (fun v => G.degree v = 6)).card = 2 := by
  classical
  let A := FiveVertices G
  have hq := sum_le_sum (s := A) (fun v hv => r94_five_quarter hc hS (mem_filter.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at hq
  change (A.card:ℚ)*(1/4) ≤ ∑ v ∈ A, clmzCharge G v at hq
  change (∑ v ∈ A, clmzCharge G v) = 1/2 at hσ
  have ha : A.card ≤ 2 := by
    have hh : (A.card:ℚ) ≤ 2 := by linarith
    exact_mod_cast hh
  have hq' := sum_le_sum (s := A) (fun v hv => r98_small_five_half_margin hc hS ha (mem_filter.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at hq'
  change (A.card:ℚ)*(1/2) ≤ ∑ v ∈ A, clmzCharge G v at hq'
  have ha1 : A.card ≤ 1 := by
    have hh : (A.card:ℚ) ≤ 1 := by linarith
    exact_mod_cast hh
  obtain ⟨x,hx⟩ := r51c_five_exists G hc hS
  have hx5 := (mem_filter.mp hx).2
  have he : A = {x} := by
    apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) _).symm
    simpa using ha1
  rw [he,sum_singleton] at hσ
  have hn4 : ∀ w, G.Adj x w → G.degree w ≠ 4 :=
    fun w e h => r44c_no_tight45 G hc hS h hx5 e.symm
  have hn5 : ∀ w, G.Adj x w → G.degree w ≠ 5 := by
    intro w e hd
    have hm : w ∈ A := mem_filter.mpr ⟨mem_univ _,hd⟩
    rw [he,mem_singleton] at hm
    exact e.ne hm.symm
  have hF := five_full_count_ge_two_R41 hc hx5
  have hid := r98_small_five_charge hc hS ha hx5
  have hsum : (fullNeighbours G x).card + (PNeighbours G x).card = 3 := by
    have hh : ((fullNeighbours G x).card:ℚ) + (PNeighbours G x).card = 3 := by linarith
    exact_mod_cast hh
  have hn2 : (fullNeighbours G x).card ≠ 2 := by
    intro h
    have hp := five_two_full_two_receivers hc hx5 h hn4
    omega
  have hf : (fullNeighbours G x).card = 3 := by omega
  have hp : PNeighbours G x = ∅ := card_eq_zero.mp (by omega)
  have hpart := r68_five_six_full_partition hc hx5 hn4 hn5
  exact ⟨x,he,hx5,hf,hp,by omega⟩

end Main7A2.AuditSpecial.MarkedBudget
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_small_five_support_bound
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_small_five_charge
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_small_five_half_margin
#print axioms Main7A2.AuditSpecial.MarkedBudget.r98_half_sigma_single
