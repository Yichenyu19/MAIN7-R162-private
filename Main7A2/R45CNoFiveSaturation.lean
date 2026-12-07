import Main7A2.R45CSaturatedFourAllFull
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r45c_saturated_four_margin (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {w y : V} (hy : G.degree y = 4)
    (hw : w ∈ fullNeighbours G y) (hsat : 3 ≤ (lowHits G w).card) :
    (4/3:ℚ) ≤ clmzCharge G y := by
  classical
  have hall := r45c_saturated_four_all_full hc hS hy hw hsat
  have hF : fullNeighbours G y = G.neighborFinset y := by
    ext u
    rw [mem_fullNeighbours,G.mem_neighborFinset]
    exact ⟨And.left,fun h => ⟨h,hall u h⟩⟩
  have hf : (fullNeighbours G y).card = 4 := by
    rw [hF,SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hsub : (fullNeighbours G y).erase w ⊆ PrivateFourSlots G y := by
    intro u hu
    obtain ⟨hun,huF⟩ := mem_erase.mp hu
    have he := r39c_four_saturated_all_other_private hc hy hw hsat u huF hun
    exact mem_filter.mpr ⟨huF,by rw [he,card_singleton]⟩
  have hp := card_le_card hsub
  rw [card_erase_of_mem hw,hf] at hp
  have hpq : (3:ℚ) ≤ (PrivateFourSlots G y).card := by exact_mod_cast hp
  have hq : 0 ≤ ((HalfFourSlots G y).card:ℚ) := by positivity
  have he := four_weighted_capacity_identity hc hy
    (fun u e h => r44c_no_tight45 G hc hS hy h e)
  rw [hf] at he
  linarith

/-- No saturated support with three quartic owners can exist
at low excess, independently of the rest of the degree domain. -/
theorem r45c_three_quartic_support_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {w : V} (hw7 : G.degree w = 7)
    (h3 : 3 ≤ ((lowHits G w).filter (fun v => G.degree v = 4)).card) : False := by
  classical
  let T := (lowHits G w).filter (fun v => G.degree v = 4)
  have hsat : 3 ≤ (lowHits G w).card := le_trans h3 (card_filter_le _ _)
  have hmargin : ∀ y ∈ T, (4/3:ℚ) ≤ clmzCharge G y := by
    intro y hy
    obtain ⟨hyL,hy4⟩ := mem_filter.mp hy
    exact r45c_saturated_four_margin G hc hS hy4
      ((mem_fullNeighbours G y w).2 ⟨((mem_lowHits G w y).1 hyL).1.symm,hw7⟩) hsat
  have hsum := sum_le_sum hmargin
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have htot := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (subset_univ T)
    (fun v _ _ => hnon v)
  have hq : (3:ℚ) ≤ T.card := by exact_mod_cast h3
  have ht := pure_charge_total_le_two hS
  linarith

/-- In the no-five ordinary domain every non-cubic full support
has at most two low neighbours. -/
theorem r45c_no_five_no_saturated (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hF : FiveVertices G = ∅)
    {w : V} (hw7 : G.degree w = 7) :
    (lowHits G w).card ≤ 2 := by
  classical
  by_contra hn
  have hC := r67_C_empty_low_excess hc hS
  have hmin := (r43c_ordinary_gateway G hc hS).2.2.2.1
  have h3 : 3 ≤ (lowHits G w).card := by omega
  have hall : ∀ y ∈ lowHits G w, G.degree y = 4 := by
    intro y hy
    obtain ⟨e,hyl⟩ := (mem_lowHits G w y).1 hy
    have hlow := hmin y
    have hn5 : G.degree y ≠ 5 := by
      intro h
      have hm : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hF] at hm
      simp at hm
    have hn3 : G.degree y ≠ 3 := by
      intro h
      obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
        (show ({y}:Finset V).card < (lowHits G w).card by simp; omega)
      obtain ⟨ev,hv5⟩ := (mem_lowHits G w v).1 hv
      have hm : w ∈ clmzC G := (mem_clmzC G w).2
        ⟨hw7,y,v,fun h => hvn (by simp [h]),e,h,ev,hv5⟩
      rw [hC] at hm
      simp at hm
    omega
  have he : (lowHits G w).filter (fun v => G.degree v = 4) = lowHits G w :=
    filter_eq_self.mpr hall
  exact r45c_three_quartic_support_impossible G hc hS hw7 (by rw [he]; exact h3)

end Main7A2
#print axioms Main7A2.r45c_saturated_four_margin
#print axioms Main7A2.r45c_three_quartic_support_impossible
#print axioms Main7A2.r45c_no_five_no_saturated
