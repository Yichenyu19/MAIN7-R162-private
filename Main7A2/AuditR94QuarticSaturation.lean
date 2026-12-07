import Main7A2.AuditR93SharedMarkActual
import Main7A2.R68CNearSevenClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The newly verified near-tight input works in the mixed ordinary
domain too: the only minimum-degree-five use was to rule out 4--5. -/
theorem r94_adjacent_five_half (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (1/2:ℚ) ≤ clmzCharge G y := by
  classical
  let B := Main7A2.GoodPairSlots G x y
  have hB := Main7A2.r68c_nearGoodFiveFive_proved hc x y e hx hy
  change 3 ≤ B.card at hB
  have hF := card_le_card (show B ⊆ fullNeighbours G y from filter_subset _ _)
  have hBG : B ⊆ GoodFiveSlots G y := by
    intro w hw
    obtain ⟨hwF,hsub⟩ := mem_filter.mp hw
    have h := card_le_card hsub
    rw [card_pair e.ne] at h
    exact mem_filter.mpr ⟨hwF,h,by simp [r67_C_empty_low_excess hc hS]⟩
  have hG := card_le_card hBG
  have hid := r43c_ordinary_five_identity hc hS hy
    (fun v ev h => r44c_no_tight45 G hc hS h hy ev.symm)
  have hFq : (3:ℚ) ≤ (fullNeighbours G y).card := by exact_mod_cast (show 3 ≤ (fullNeighbours G y).card by omega)
  have hGq : (3:ℚ) ≤ (GoodFiveSlots G y).card := by exact_mod_cast (show 3 ≤ (GoodFiveSlots G y).card by omega)
  have hm : (0:ℚ) ≤ (MidFiveSlots G y).card := by positivity
  have hp : (0:ℚ) ≤ (PNeighbours G y).card := by positivity
  linarith

theorem r94_five_quarter (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {y : V} (hy : G.degree y = 5) : (1/4:ℚ) ≤ clmzCharge G y := by
  by_cases h : ∃ x, G.Adj x y ∧ G.degree x = 5
  · obtain ⟨x,e,hx⟩ := h
    linarith [r94_adjacent_five_half hc hS e hx hy]
  · exact r43c_ordinary_five_quarter hc hS hy (fun v e hv => h ⟨v,e.symm,hv⟩)

theorem r94_quartic_full_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p : V} (hp : G.degree p = 4) : (fullNeighbours G p).card = 4 := by
  classical
  have he : fullNeighbours G p = G.neighborFinset p := by
    ext v
    rw [mem_fullNeighbours,G.mem_neighborFinset]
    exact ⟨And.left,fun e => ⟨e,Main7A2.r51c_quartic_all_full G hc hS hp v e⟩⟩
  rw [he,SimpleGraph.card_neighborFinset_eq_degree,hp]

/-- A real triple support costs its quartic owner at least 4/3. -/
theorem r94_quartic_triple_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p w : V} (hp : G.degree p = 4) (hw : w ∈ fullNeighbours G p)
    (ht : 3 ≤ (lowHits G w).card) : (4/3:ℚ) ≤ clmzCharge G p := by
  classical
  have hf := r94_quartic_full_card hc hS hp
  have hsub : (fullNeighbours G p).erase w ⊆ PrivateFourSlots G p := by
    intro u hu
    obtain ⟨hne,huF⟩ := mem_erase.mp hu
    have he := r39c_four_saturated_all_other_private hc hp hw ht u huF hne
    exact mem_filter.mpr ⟨huF,by rw [he,card_singleton]⟩
  have hcard := card_le_card hsub
  rw [card_erase_of_mem hw,hf] at hcard
  have hP : (3:ℚ) ≤ (PrivateFourSlots G p).card := by exact_mod_cast (show 3 ≤ (PrivateFourSlots G p).card by omega)
  have hH : (0:ℚ) ≤ (HalfFourSlots G p).card := by positivity
  have hi := four_weighted_capacity_identity hc hp
    (fun v e h => r44c_no_tight45 G hc hS hp h e)
  rw [hf] at hi
  norm_num at hi
  linarith

theorem r94_no_two_triple_quartics (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p q u v : V} (hp : G.degree p = 4) (hq : G.degree q = 4)
    (hu : u ∈ fullNeighbours G p) (hv : v ∈ fullNeighbours G q)
    (hu3 : 3 ≤ (lowHits G u).card) (hv3 : 3 ≤ (lowHits G v).card) : p = q := by
  classical
  by_contra hn
  have h1 := r94_quartic_triple_charge hc hS hp hu hu3
  have h2 := r94_quartic_triple_charge hc hS hq hv hv3
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hsum := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G)
    (subset_univ ({p,q}:Finset V)) (fun v _ _ => hnon v)
  rw [sum_pair hn] at hsum
  have ht := pure_charge_total_le_two (G := G) hS
  linarith

/-- There is at most one full triple support that has a quartic leg. -/
theorem r94_unique_quartic_triple_support (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p q u v : V} (hp : G.degree p = 4) (hq : G.degree q = 4)
    (hu : u ∈ fullNeighbours G p) (hv : v ∈ fullNeighbours G q)
    (hu3 : 3 ≤ (lowHits G u).card) (hv3 : 3 ≤ (lowHits G v).card) : u = v := by
  have he := r94_no_two_triple_quartics hc hS hp hq hu hv hu3 hv3
  subst q
  by_contra hn
  have h := r39c_four_saturated_all_other_private hc hp hu hu3 v hv (fun h => hn h.symm)
  rw [h,card_singleton] at hv3
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r94_adjacent_five_half
#print axioms Main7A2.AuditSpecial.r94_five_quarter
#print axioms Main7A2.AuditSpecial.r94_quartic_full_card
#print axioms Main7A2.AuditSpecial.r94_quartic_triple_charge
#print axioms Main7A2.AuditSpecial.r94_no_two_triple_quartics
#print axioms Main7A2.AuditSpecial.r94_unique_quartic_triple_support
