import Main7A2.R47CNoFiveCleanJoint
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Good full supports of a six-neighbour belong to the clean
or private-four pool of its quartic owner. -/
theorem r47c_six_private_clean_lower (hc : SevenCritical G)
    {v s : V} (hv : G.degree v = 4) (hs : G.degree s = 6)
    (e : G.Adj v s) :
    4 ≤ (PrivateFourSlots G v).card + ((ActualClean G).filter (G.Adj s)).card := by
  classical
  let A := (fullNeighbours G s).filter (fun w => lowHits G w ⊆ {v})
  let Z := (ActualClean G).filter (G.Adj s)
  have hA : 4 ≤ A.card := r46c_six_four_four_good hc (show SixFourRoot G v s from ⟨e,hv,hs⟩)
  have hsub : A ⊆ PrivateFourSlots G v ∪ Z := by
    intro w hw
    obtain ⟨hwF,hL⟩ := mem_filter.mp hw
    obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwF
    by_cases h0 : (lowHits G w).card = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw7,h0⟩,esw⟩)
    obtain ⟨u,hu⟩ := card_ne_zero.mp h0
    have he : u = v := mem_singleton.mp (hL hu)
    subst u
    have hL' := Subset.antisymm hL (singleton_subset_iff.mpr hu)
    exact mem_union_left _ (mem_filter.mpr ⟨(mem_fullNeighbours G v w).2
      ⟨((mem_lowHits G w v).1 hu).1.symm,hw7⟩,by rw [hL',card_singleton]⟩)
  have h := card_le_card hsub
  have hh := card_union_le (PrivateFourSlots G v) Z
  change 4 ≤ (PrivateFourSlots G v).card + Z.card
  omega

/-- A P-type quartic requires exactly one clean receiver and
all three full supports private. -/
theorem r47c_P_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 3) :
    (ActualClean G).card = 1 ∧ (PrivateFourSlots G v).card = 3 ∧ clmzCharge G v = 1 := by
  classical
  obtain ⟨s,hs,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv,hf]; decide)
  have e := (G.mem_neighborFinset v s).1 hs
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le s
  have hn5 : G.degree s ≠ 5 := fun h => r44c_no_tight45 G hc hS hv h e
  have hn7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨e,h⟩)
  have hs6 : G.degree s = 6 := by omega
  have hP := r47c_six_private_clean_lower G hc hv hs6 e
  have hpmax := card_filter_le (s := fullNeighbours G v) (fun w => (lowHits G w).card = 1)
  change (PrivateFourSlots G v).card ≤ (fullNeighbours G v).card at hpmax
  have hzmax := r43c_ordinary_clean_le_two G hc hS
  have hz' := card_filter_le (s := ActualClean G) (G.Adj s)
  have hn2 : (ActualClean G).card ≠ 2 := by
    intro h
    have ht := (r46c_two_clean_only_H G hc hS hF h hv).1
    omega
  have hz : (ActualClean G).card = 1 := by omega
  have hp : (PrivateFourSlots G v).card = 3 := by omega
  have he := r45c_no_five_four_exact_charge G hc hS hF hv
  rw [hf,hp] at he
  exact ⟨hz,hp,by linarith⟩

theorem r47c_P_unique_quartic (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 3) :
    degreeClass G 4 = {v} := by
  classical
  obtain ⟨hz,hp,hμ⟩ := r47c_P_profile G hc hS hF hv hf
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz,hF,sum_empty] at hb
  norm_num at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  apply Subset.antisymm
  · intro w hw
    rw [mem_singleton]
    by_contra hn
    have hn' : w ≠ v := hn
    have hw4 := (mem_degreeClass G w 4).1 hw
    have hpw : (1/2:ℚ) ≤ clmzCharge G w := by
      have h := r45c_no_five_four_types G hc hS hF hw4
      dsimp only at h
      rcases h with h | h | h
      · have hz2 := r46c_H_forces_two_clean G hc hS hw4 h.1
        omega
      · exact h.2.2
      · have hh := r46c_no_five_all_full_margin G hc hS hF hw4 h.1
        linarith
    have hsub : ({v,w}:Finset V) ⊆ degreeClass G 4 := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with he | he
      · rw [he]; exact (mem_degreeClass G v 4).2 hv
      · rw [he]; exact hw
    have hle := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) hsub
      (fun u _ _ => hnon u)
    rw [sum_pair hn'.symm] at hle
    linarith
  · exact singleton_subset_iff.mpr ((mem_degreeClass G v 4).2 hv)

end Main7A2
#print axioms Main7A2.r47c_six_private_clean_lower
#print axioms Main7A2.r47c_P_profile
#print axioms Main7A2.r47c_P_unique_quartic
