import Main7A2.R45CNoFiveSaturation
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r45c_no_five_four_exact_charge (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hF : FiveVertices G = ∅)
    {v : V} (hv : G.degree v = 4) :
    clmzCharge G v = -2 + ((fullNeighbours G v).card:ℚ)/2 +
      ((PrivateFourSlots G v).card:ℚ)/2 := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hdis : Disjoint P H := by
    apply disjoint_left.mpr
    intro w hw hh
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp hh).2
    omega
  have hU : P ∪ H = F := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro w hw
    have h7 := ((mem_fullNeighbours G v w).1 hw).2
    have hlo := (four_full_low_card hc hv hw).1
    have hhi := r45c_no_five_no_saturated G hc hS hF h7
    have h : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
  have h := congrArg Finset.card hU
  rw [card_union_of_disjoint hdis] at h
  have hq : (P.card:ℚ) + H.card = F.card := by exact_mod_cast h
  have he := four_weighted_capacity_identity hc hv
    (fun u e h => r44c_no_tight45 G hc hS hv h e)
  change clmzCharge G v = -2 + (F.card:ℚ)/3 + 2*(P.card:ℚ)/3 + (H.card:ℚ)/6 at he
  change clmzCharge G v = -2 + (F.card:ℚ)/2 + (P.card:ℚ)/2
  linarith

/-- Exact type split; the unresolved all-full case is explicitly
left with its true private cardinality, rather than assuming two. -/
theorem r45c_no_five_four_types (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hF : FiveVertices G = ∅)
    {v : V} (hv : G.degree v = 4) :
    let f := (fullNeighbours G v).card
    let p := (PrivateFourSlots G v).card
    (f = 2 ∧ p = 2 ∧ clmzCharge G v = 0) ∨
    (f = 3 ∧ 2 ≤ p ∧ (1/2:ℚ) ≤ clmzCharge G v) ∨
    (f = 4 ∧ clmzCharge G v = (p:ℚ)/2) := by
  classical
  dsimp only
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  have hfmax := fullNeighbours_card_le G v
  rw [hv] at hfmax
  have hpmax : P.card ≤ F.card := card_filter_le _ _
  change F.card ≤ 4 at hfmax
  have he := r45c_no_five_four_exact_charge G hc hS hF hv
  by_cases hf4 : F.card = 4
  · exact .inr (.inr ⟨hf4,by rw [hf4] at he; norm_num at he; linarith⟩)
  obtain ⟨s,hs,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show F.card < (G.neighborFinset v).card by rw [SimpleGraph.card_neighborFinset_eq_degree,hv]; omega)
  have e := (G.mem_neighborFinset v s).1 hs
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le s
  have hn5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs6 : G.degree s = 6 := by omega
  let R : FourSixRoot G s v := ⟨e.symm,hs6,hv⟩
  have hfmin : 2 ≤ F.card := R.full_count_ge_two hc
  by_cases hf3 : F.card = 3
  · obtain ⟨T,hT,hpriv,hcard⟩ := four_six_at_least_two_private hc R (by change 3 ≤ F.card; omega)
    have hsub : T ⊆ P := by
      intro w hw
      exact mem_filter.mpr ⟨hT hw,by rw [hpriv w hw,card_singleton]⟩
    have hp := card_le_card hsub
    have hpq : (2:ℚ) ≤ P.card := by exact_mod_cast (show 2 ≤ P.card by omega)
    change clmzCharge G v = -2 + (F.card:ℚ)/2 + (P.card:ℚ)/2 at he
    rw [hf3] at he
    exact .inr (.inl ⟨hf3,show 2 ≤ P.card by omega,by linarith⟩)
  have hf2 : F.card = 2 := by omega
  have hnon := four_charge_nonneg hc hv
  have hq : (2:ℚ) ≤ P.card := by
    change clmzCharge G v = -2 + (F.card:ℚ)/2 + (P.card:ℚ)/2 at he
    rw [hf2] at he
    linarith
  have hp2 : P.card = 2 := by
    have h := (show 2 ≤ P.card by exact_mod_cast hq)
    omega
  change clmzCharge G v = -2 + (F.card:ℚ)/2 + (P.card:ℚ)/2 at he
  rw [hf2,hp2] at he
  exact .inl ⟨hf2,hp2,by linarith⟩

theorem r45c_two_clean_no_five_quartics (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hF : FiveVertices G = ∅)
    (hz : (ActualClean G).card = 2)
    {v : V} (hv : G.degree v = 4) :
    ((fullNeighbours G v).card = 2 ∧ (PrivateFourSlots G v).card = 2) ∨
    ((fullNeighbours G v).card = 4 ∧ (PrivateFourSlots G v).card = 0) := by
  classical
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz,hF,sum_empty] at hb
  norm_num at hb
  have hn := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hle := single_le_sum (f := clmzCharge G) (fun w _ => hn w)
    ((mem_degreeClass G v 4).2 hv)
  have hzero : clmzCharge G v = 0 := by linarith [hn v]
  have h := r45c_no_five_four_types G hc hS hF hv
  dsimp only at h
  rcases h with h | h | h
  · exact .inl ⟨h.1,h.2.1⟩
  · linarith [h.2.2]
  · refine .inr ⟨h.1,?_⟩
    have hq : ((PrivateFourSlots G v).card:ℚ) = 0 := by linarith [h.2]
    exact_mod_cast hq

end Main7A2
#print axioms Main7A2.r45c_no_five_four_exact_charge
#print axioms Main7A2.r45c_no_five_four_types
#print axioms Main7A2.r45c_two_clean_no_five_quartics
