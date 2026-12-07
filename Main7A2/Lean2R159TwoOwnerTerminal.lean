import Main7A2.Lean2R159TwoOwnerIncidenceLower
open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_owner_internal_zero {x y : V} (hA : FiveVertices G={x,y})
    (hxy : x≠y) (hind : ¬ G.Adj x y) :
    edgesBetween G (FiveVertices G) (FiveVertices G)=0 := by
  unfold edgesBetween
  simp only [hA,sum_pair hxy]
  have hx := pair_five_row hA hxy x
  have hy := pair_five_row hA hxy y
  have hxx : ¬G.Adj x x := fun e => e.ne rfl
  have hyy : ¬G.Adj y y := fun e => e.ne rfl
  have hyx : ¬G.Adj y x := fun e => hind e.symm
  simp [hxx,hyy,hind,hyx] at hx hy
  rw [← hA] 
  omega

theorem two_private_few_oriented (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hind : ¬ G.Adj x y) (hp : (ActualFiveReceivers G).card≤1)
    (hpx : (PNeighbours G x).card=0) : False := by
  classical
  obtain ⟨hx1,hy1,hz,hn,hFx,hFy⟩ := two_owner_profile hc hS hA dx dy hxy hind
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair hxy]
  have hg := r99_no_cubic_single_private_five hc hS hz hn hp
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let A := FiveVertices G
  let M := MixedOwned G
  let T := DoubleFull G
  let P := ActualFiveReceivers G
  let U := PureOwned G
  let X := ThreeOwnerSixRow G x
  let Y := ThreeOwnerSixRow G y
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  have h0 := two_owner_internal_zero hA hxy hind
  have hcharge : (∑ v∈FiveVertices G,clmzCharge G v)=2 := by rw [hA,sum_pair hxy,hx1,hy1]; norm_num
  have hi := Main7A2.Lean2R158.mixed_credit_sum hc hS
  rw [hcharge,ha] at hi
  have hi' : 4*(U.card:ℤ)+2*(M.card:ℤ)=16 := by
    have h : 4*(U.card:ℚ)+2*(M.card:ℚ)=16 := by
      change 4*((PureOwned G).card:ℚ)+2*((MixedOwned G).card:ℚ)=16
      linarith
    exact_mod_cast h
  have hb := r97_exact_marked_budget hc hS
  rw [hcharge,h0,ha,hz,card_empty] at hb
  norm_num at hb
  have hb' : Budget G+(M.card:ℤ)=6 := by
    have h : (Budget G:ℚ)+(M.card:ℚ)=6 := by change (Budget G:ℚ)+((MixedOwned G).card:ℚ)=6; linarith
    exact_mod_cast h
  have hnon := r95_budget_nonneg hc
  have hM6 : M.card≤6 := by omega
  have hquart := (r97_quartic_boundary_even hc hS).2.1
  rw [hn,card_empty,zero_add] at hquart
  change 2*(degreeClass G 4).card≤M.card at hquart
  have ht := r97_double_quartic_count hc hS
  change T.card≤(degreeClass G 4).card at ht
  have ht3 : T.card≤3 := by omega
  obtain ⟨hJ,hmark⟩ := marked_incidence_two hc hS hA dx dy hxy hind hz hp hFx hFy
  change J=(P.card:ℤ)+2 at hJ
  change (MarkedSix G).card=P.card+2 at hmark
  have hd := no_shared_mark hc hS hA dx dy hxy hz hp
  have hdeg := five_degree_identity hc hS (fun _ _ d5 d4 e => r44c_no_tight45 G hc hS d4 d5 e.symm)
  rw [h0,ha] at hdeg
  change 0+J+edgesBetween G A Q=5*(2:ℤ) at hdeg
  have hu := incidence_upper_param hc hS hz hn hg 1 (by omega)
    (fun q hq => double_full_row_cap hc hS hq)
  change I+edgesBetween G A Q≤4*(U.card:ℤ)+2*(M.card:ℤ)+1*(T.card:ℤ) at hu
  have hiU : I≤6+J+(T.card:ℤ) := by omega
  have hl := incidence_lower_marked hc
  change 2*(W.card:ℤ)+(MarkedSix G).card≤I at hl
  have hmW := card_le_card (mark_subset_six (G:=G))
  change (MarkedSix G).card≤W.card at hmW
  have hw : 2≤W.card ∧ W.card≤4 := by omega
  have hpartx := r68_five_six_full_partition hc dx
    (fun v e d => r44c_no_tight45 G hc hS d dx e.symm) (isolate_of_two hA hind)
  have hparty := r68_five_six_full_partition hc dy
    (fun v e d => r44c_no_tight45 G hc hS d dy e.symm)
    (isolate_of_two (by rwa [pair_comm]) (fun e => hind e.symm))
  change (fullNeighbours G x).card+X.card=5 at hpartx
  change (fullNeighbours G y).card+Y.card=5 at hparty
  have hxcard : X.card=1 := by omega
  obtain ⟨hPe,hPd⟩ := owner_private_partition hA hxy
  have hPcount : P.card=(PNeighbours G x).card+(PNeighbours G y).card := by
    dsimp [P]
    rw [hPe,card_union_of_disjoint hPd]
  have hycard : Y.card=P.card+1 := by omega
  obtain ⟨s,hs⟩ := card_pos.mp (show 0<X.card by omega)
  have hcross := cross_free_if_private_zero hc hS hA dx dy hxy hz hpx hd s hs
  have hnot : s∉Y := fun h => disjoint_left.mp hd hs h
  have hlcross := incidence_lower_cross hc hS s Y (six_row_subset x hs) (six_row_subset y) hnot hcross.2
  change (W.card:ℤ)*(7-(W.card:ℤ))+2*(Y.card:ℤ)≤I+J at hlcross
  have hw2 : W.card=2 := by
    rcases (show W.card=2 ∨ W.card=3 ∨ W.card=4 by omega) with h|h|h
    · exact h
    · rw [h] at hlcross
      norm_num at hlcross
      omega
    · rw [h] at hlcross
      norm_num at hlcross
      omega
  have hP0 : P.card=0 := by omega
  have hpy : (PNeighbours G y).card=0 := by omega
  have hMW : MarkedSix G=W := eq_of_subset_of_card_le mark_subset_six (by omega)
  have hcrossx := cross_free_if_private_zero hc hS hA dx dy hxy hz hpx hd
  have hcrossy := cross_free_if_private_zero hc hS (by rwa [pair_comm]) dy dx hxy.symm hz hpy hd.symm
  have hT0 (q : V) (hq : q∈T) : neighboursIn G W q≤0 := by
    rw [r35c_neighboursIn_card]
    have he : W.filter (G.Adj q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hvW,e⟩ := mem_filter.mp hv
      have hvM : v∈MarkedSix G := hMW.symm ▸ hvW
      rw [two_mark_union hA] at hvM
      have hvT : q∈(DoubleFull G).filter (G.Adj v) := mem_filter.mpr ⟨hq,e.symm⟩
      have hpos := card_pos.mpr ⟨q,hvT⟩
      rcases mem_union.mp hvM with hvx|hvy
      · have h := (hcrossx v hvx).1
        rw [r35c_neighboursIn_card] at h
        omega
      · have h := (hcrossy v hvy).1
        rw [r35c_neighboursIn_card] at h
        omega
    rw [he,card_empty]
    norm_num
  have hu0 := incidence_upper_param hc hS hz hn hg 0 (by omega) hT0
  change I+edgesBetween G A Q≤4*(U.card:ℤ)+2*(M.card:ℤ)+0*(T.card:ℤ) at hu0
  rw [hw2] at hlcross
  norm_num at hlcross
  omega

theorem two_independent_named_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hind : ¬ G.Adj x y) : False := by
  by_cases hp : (ActualFiveReceivers G).card≤1
  · obtain ⟨he,hd⟩ := owner_private_partition hA hxy
    have h := congrArg Finset.card he
    rw [card_union_of_disjoint hd] at h
    by_cases hx : (PNeighbours G x).card=0
    · exact two_private_few_oriented hc hS hA dx dy hxy hind hp hx
    · exact two_private_few_oriented hc hS (by rwa [pair_comm]) dy dx hxy.symm
        (fun e => hind e.symm) hp (by omega)
  · exact two_private_many_impossible hc hS hA dx dy hxy hind (by omega)

/-- Exact package 07, including the entire P≥2 and P≤1 branches. -/
theorem two_independent_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (ha : (FiveVertices G).card=2)
    (hind : ∀ x∈FiveVertices G, ∀ y∈FiveVertices G, ¬ G.Adj x y) : False := by
  obtain ⟨x,y,hxy,hA⟩ := card_eq_two.mp ha
  have hx : x∈FiveVertices G := by rw [hA]; simp
  have hy : y∈FiveVertices G := by rw [hA]; simp
  exact two_independent_named_impossible hc hS hA (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy (hind x hx y hy)

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.two_private_few_oriented
#print axioms Main7A2.Lean2R159.two_independent_impossible
