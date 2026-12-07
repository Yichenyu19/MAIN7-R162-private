import Main7A2.AuditR94QuarticSaturation
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r94_triple_other_low_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) {v : V} (hv : v ∈ lowHits G w)
    (hn : v ≠ p) : G.degree v = 5 := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G p w).1 hw
  obtain ⟨ev,hvle⟩ := (mem_lowHits G w v).1 hv
  have hlo := r68_ordinary_min_degree hc hS v
  have hn3 : G.degree v ≠ 3 := by
    intro h3
    have he := r68_cubic_neighbour_private hc hS h3 ev.symm
    rw [he,card_singleton] at ht
    omega
  have hn4 : G.degree v ≠ 4 := by
    intro h4
    exact hn (r94_no_two_triple_quartics hc hS h4 hp
      ((mem_fullNeighbours G v w).2 ⟨ev.symm,h7⟩) hw ht ht)
  omega

theorem r94_triple_five_count (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) :
    (FiveVertices G).card = 2 ∧ lowHits G w = insert p (FiveVertices G) ∧
    (ActualClean G).card = 0 := by
  classical
  let A := FiveVertices G
  let D := (lowHits G w).erase p
  have hpL : p ∈ lowHits G w :=
    (mem_lowHits G w p).2 ⟨((mem_fullNeighbours G p w).1 hw).1.symm,by omega⟩
  have hcap := (four_full_low_card hc hp hw).2
  have hD : D.card = 2 := by
    dsimp [D]
    rw [card_erase_of_mem hpL]
    omega
  have hsub : D ⊆ A := by
    intro v hv
    obtain ⟨hn,hvL⟩ := mem_erase.mp hv
    exact mem_filter.mpr ⟨mem_univ _,r94_triple_other_low_five hc hS hp hw ht hvL hn⟩
  have ha := card_le_card hsub
  have h4 := r94_quartic_triple_charge hc hS hp hw ht
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4sum := single_le_sum (f := clmzCharge G) (fun v _ => hn v) ((mem_degreeClass G p 4).2 hp)
  have h5sum := sum_le_sum (s := A) (fun v hv => r94_five_quarter hc hS (mem_filter.mp hv).2)
  simp only [sum_const,nsmul_eq_mul] at h5sum
  have hb := Main7A2.r43c_ordinary_joint_budget G hc hS
  change ((ActualClean G).card:ℚ) + (∑ v ∈ degreeClass G 4, clmzCharge G v) +
    (∑ v ∈ A, clmzCharge G v) ≤ 2 at hb
  have haL : (2:ℚ) ≤ A.card := by exact_mod_cast (show 2 ≤ A.card by omega)
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have haU : (A.card:ℚ) ≤ 8/3 := by linarith
  have ha2 : A.card = 2 := by
    have hlt : (A.card:ℚ) < 3 := by linarith
    have hlt' : A.card < 3 := by exact_mod_cast hlt
    omega
  have he : D = A := eq_of_subset_of_card_le hsub (by omega)
  have hzlt : ((ActualClean G).card:ℚ) < 1 := by linarith
  have hzlt' : (ActualClean G).card < 1 := by exact_mod_cast hzlt
  refine ⟨ha2,?_,by omega⟩
  change lowHits G w = insert p A
  rw [← he]
  exact (insert_erase hpL).symm

theorem r94_triple_fives_independent (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card)
    {x y : V} (hx : G.degree x = 5) (hy : G.degree y = 5) : ¬ G.Adj x y := by
  classical
  intro e
  have h4 := r94_quartic_triple_charge hc hS hp hw ht
  have h1 := r94_adjacent_five_half hc hS e hx hy
  have h2 := r94_adjacent_five_half hc hS e.symm hy hx
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G)
    (subset_univ ({p,x,y}:Finset V)) (fun v _ _ => hn v)
  have hpx : p ≠ x := by intro h; rw [h,hx] at hp; omega
  have hpy : p ≠ y := by intro h; rw [h,hy] at hp; omega
  rw [sum_insert (show p ∉ ({x,y}:Finset V) by simp [hpx,hpy]),sum_pair e.ne] at hsum
  have htotal := pure_charge_total_le_two (G := G) hS
  linarith

/-- All other full supports have at most two low neighbours. -/
theorem r94_triple_unique_globally (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) {u : V} (hu : G.degree u = 7)
    (hu3 : 3 ≤ (lowHits G u).card) : u = w := by
  classical
  obtain ⟨ha,_,_⟩ := r94_triple_five_count hc hS hp hw ht
  by_contra hn
  have hsub : lowHits G u ⊆ FiveVertices G := by
    intro v hv
    obtain ⟨e,hvle⟩ := (mem_lowHits G u v).1 hv
    have hlo := r68_ordinary_min_degree hc hS v
    have hn3 : G.degree v ≠ 3 := by
      intro h
      have hh := r68_cubic_neighbour_private hc hS h e.symm
      rw [hh,card_singleton] at hu3
      omega
    have hn4 : G.degree v ≠ 4 := by
      intro h
      exact hn (r94_unique_quartic_triple_support hc hS h hp
        ((mem_fullNeighbours G v u).2 ⟨e.symm,hu⟩) hw hu3 ht)
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hh := card_le_card hsub
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r94_triple_other_low_five
#print axioms Main7A2.AuditSpecial.r94_triple_five_count
#print axioms Main7A2.AuditSpecial.r94_triple_fives_independent
#print axioms Main7A2.AuditSpecial.r94_triple_unique_globally
