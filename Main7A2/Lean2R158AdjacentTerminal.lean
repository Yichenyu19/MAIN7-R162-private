import Main7A2.Lean2R158AdjacentBudget

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem no_quartic_of_small_boundary (hc : SevenCritical G) (hS : defectSum G≤2)
    (hb : (PrivateQuarticSupports G).card+(MixedOwned G).card≤3) :
    ∀ v, G.degree v≠4 := by
  obtain ⟨he,hl,hn⟩ := r97_quartic_boundary_even hc hS
  obtain ⟨t,ht⟩ := he
  intro v dv
  have hp : 0<(degreeClass G 4).card := card_pos.mpr ⟨v,(mem_degreeClass G v 4).2 dv⟩
  omega

theorem no_low_terminal (hc : SevenCritical G) (hS : defectSum G≤2)
    (h4 : ∀ v, G.degree v≠4) (hg : (degreeClass G 3).card=0) : False := by
  apply r78c_min_five_small_density hc hS _ Main7A2.Lean0R140.density_verified
  intro v
  have hm := r68_ordinary_min_degree hc hS v
  have h3 : G.degree v≠3 := by
    intro hd
    have hp := card_pos.mpr ⟨v,(mem_degreeClass G v 3).2 hd⟩
    omega
  have h4v := h4 v
  omega

theorem private_five_in_pure {q : V} (hq : q∈ActualFiveReceivers G) :
    q∈PureOwned G := by
  obtain ⟨_,dq,v,dv,hL⟩ := mem_filter.mp hq
  have hn : v∈lowHits G q := by rw [hL]; simp
  have ev := ((mem_lowHits G q v).1 hn).1
  have hF : ((FiveVertices G).filter (G.Adj q)).Nonempty :=
    ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dv⟩,ev⟩⟩
  have hpos := card_pos.mpr hF
  have hposI : 0<neighboursIn G (FiveVertices G) q := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast hpos
  have hsplit := lowHits_split (G:=G) q
  rw [hL,card_singleton] at hsplit
  have hlow : 0≤neighboursIn G (Low G) q := by rw [r35c_neighboursIn_card]; positivity
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G q 7).2 dq,by omega⟩,by omega⟩

theorem full_neighbour_owned {v q : V} (dv : G.degree v=5) (hq : q∈fullNeighbours G v) :
    q∈PureOwned G ∪ MixedOwned G := by
  obtain ⟨ev,dq⟩ := (mem_fullNeighbours G v q).1 hq
  have hF : 0<neighboursIn G (FiveVertices G) q := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dv⟩,ev.symm⟩⟩
  have hqQ := (mem_degreeClass G q 7).2 dq
  by_cases h : neighboursIn G (Low G) q=0
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hqQ,h⟩,hF⟩)
  · have hnon : 0≤neighboursIn G (Low G) q := by rw [r35c_neighboursIn_card]; positivity
    exact mem_union_right _ (mem_filter.mpr ⟨hqQ,hF,by omega⟩)

theorem mixed_has_owner {q : V} (hq : q∈MixedOwned G) :
    ∃ v, G.degree v=5 ∧ q∈fullNeighbours G v := by
  obtain ⟨hq7,hF,_⟩ := mem_filter.mp hq
  rw [r35c_neighboursIn_card] at hF
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((FiveVertices G).filter (G.Adj q)).card by omega)
  exact ⟨v,(mem_filter.mp (mem_filter.mp hv).1).2,
    (mem_fullNeighbours G v q).2 ⟨(mem_filter.mp hv).2.symm,(mem_degreeClass G q 7).1 hq7⟩⟩

theorem pure_has_owner {q : V} (hq : q∈PureOwned G) :
    ∃ v, G.degree v=5 ∧ q∈fullNeighbours G v := by
  obtain ⟨hq7,hF⟩ := mem_filter.mp hq
  rw [r35c_neighboursIn_card] at hF
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((FiveVertices G).filter (G.Adj q)).card by omega)
  exact ⟨v,(mem_filter.mp (mem_filter.mp hv).1).2,
    (mem_fullNeighbours G v q).2 ⟨(mem_filter.mp hv).2.symm,(mem_degreeClass G q 7).1 (mem_filter.mp hq7).1⟩⟩

theorem private_has_owner {q : V} (hq : q∈ActualFiveReceivers G) :
    ∃ v, G.degree v=5 ∧ q∈fullNeighbours G v ∧ lowHits G q={v} := by
  obtain ⟨_,dq,v,dv,hL⟩ := mem_filter.mp hq
  have hv : v∈lowHits G q := by rw [hL]; simp
  exact ⟨v,dv,(mem_fullNeighbours G v q).2 ⟨((mem_lowHits G q v).1 hv).1.symm,dq⟩,hL⟩

theorem two_pairs_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y a b : V} (e : G.Adj x y) (f : G.Adj a b)
    (dx : G.degree x=5) (dy : G.degree y=5) (da : G.degree a=5) (db : G.degree b=5)
    (hxa : x≠a) (hxb : x≠b) (hya : y≠a) (hyb : y≠b) : False := by
  classical
  let A := FiveVertices G
  let S : Finset V := {x,y,a,b}
  have hSsub : S⊆A := by
    intro v hv
    change v∈({x,y,a,b}:Finset V) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,dx⟩
    · exact mem_filter.mpr ⟨mem_univ _,dy⟩
    · exact mem_filter.mpr ⟨mem_univ _,da⟩
    · exact mem_filter.mpr ⟨mem_univ _,db⟩
  have hSc : S.card=4 := by
    dsimp [S]
    rw [card_insert_of_notMem (by simp [e.ne,hxa,hxb]),
      card_insert_of_notMem (by simp [hya,hyb]),card_pair f.ne]
  have hhalf (v : V) (hv : v∈S) : (1/2:ℚ)≤clmzCharge G v := by
    change v∈({x,y,a,b}:Finset V) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact r94_adjacent_five_half hc hS e.symm dy dx
    · exact r94_adjacent_five_half hc hS e dx dy
    · exact r94_adjacent_five_half hc hS f.symm db da
    · exact r94_adjacent_five_half hc hS f da db
  have hs := sum_le_sum (s:=S) hhalf
  simp only [sum_const,nsmul_eq_mul,hSc] at hs
  norm_num at hs
  have hb := r97_exact_ordinary_budget hc hS
  change (∑ v∈A,clmzCharge G v)+((ActualClean G).card:ℚ)+((PrivateQuarticSupports G).card:ℚ)/2=2 at hb
  have hZ : (0:ℚ)≤(ActualClean G).card := by positivity
  have hN : (0:ℚ)≤(PrivateQuarticSupports G).card := by positivity
  have hnon (v : V) (_ : v∈A) : 0≤clmzCharge G v := (r43c_ordinary_gateway G hc hS).2.2.2.2 v
  have hSle := sum_le_sum_of_subset_of_nonneg (f:=clmzCharge G) hSsub (fun v hv _ => hnon v hv)
  have hSsum : (∑ v∈S,clmzCharge G v)=2 := by linarith
  have hNe : (PrivateQuarticSupports G).card=0 := by
    have h : ((PrivateQuarticSupports G).card:ℚ)=0 := by linarith
    exact_mod_cast h
  have hA : A=S := by
    apply Subset.antisymm _ hSsub
    intro v hv
    by_contra hn
    have hin : insert v S⊆A := insert_subset hv hSsub
    have hle := sum_le_sum_of_subset_of_nonneg (f:=clmzCharge G) hin (fun w hw _ => hnon w hw)
    rw [sum_insert hn,hSsum] at hle
    have hp := r94_five_quarter hc hS (mem_filter.mp hv).2
    linarith
  have heq (v : V) (hv : v∈S) : clmzCharge G v=1/2 := by
    have hd := sum_le_sum (s:=S.erase v) (fun w hw => hhalf w (mem_erase.mp hw).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hSc] at hd
    norm_num at hd
    have hsplit := sum_erase_add (f:=clmzCharge G) (a:=v) S hv
    linarith [hhalf v hv]
  have hrow (v : V) (dv : G.degree v=5) (q : V) (hq : q∈fullNeighbours G v) :
      (lowHits G q).card=2 ∧ ∀ z∈lowHits G q, G.degree z=5 := by
    have hv : v∈S := hA ▸ (mem_filter.mpr ⟨mem_univ _,dv⟩ : v∈A)
    have hch := heq v hv
    change v∈({x,y,a,b}:Finset V) at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · have h := (half_pair_pure_mixed hc hS e.symm dy dx hch).2 q hq
      rw [h,card_pair e.ne.symm]
      simp [dy,dx]
    · have h := (half_pair_pure_mixed hc hS e dx dy hch).2 q hq
      rw [h,card_pair e.ne]
      simp [dx,dy]
    · have h := (half_pair_pure_mixed hc hS f.symm db da hch).2 q hq
      rw [h,card_pair f.ne.symm]
      simp [db,da]
    · have h := (half_pair_pure_mixed hc hS f da db hch).2 q hq
      rw [h,card_pair f.ne]
      simp [da,db]
  have hp0 : ActualFiveReceivers G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨v,dv,hqF,hL⟩ := private_has_owner hq
    have hh := (hrow v dv q hqF).1
    rw [hL,card_singleton] at hh
    omega
  have hm0 : MixedOwned G=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨v,dv,hqF⟩ := mixed_has_owner hq
    have hh := (mem_filter.mp hq).2.2
    rw [r35c_neighboursIn_card] at hh
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<((Low G).filter (G.Adj q)).card by omega)
    have dz := (mem_filter.mp (mem_filter.mp hz).1).2
    have hzL := (mem_lowHits G q z).2 ⟨(mem_filter.mp hz).2,by omega⟩
    have dz5 := (hrow v dv q hqF).2 z hzL
    omega
  exact no_low_terminal hc hS (no_quartic_of_small_boundary hc hS (by simp [hNe,hm0]))
    (r99_no_cubic_without_private_five hc hS hp0)

end Main7A2.Lean2R158
#print axioms Main7A2.Lean2R158.two_pairs_impossible
