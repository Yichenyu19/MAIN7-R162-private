import Main7A2.Lean1R143HighCountEntrance

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A double-six owner cannot see two triples on only four owners:
the two sets of other five-neighbours are disjoint and have size two. -/
theorem four_owner_double_six_mid_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 4)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    {y : V} (hy : y ∈ FiveVertices G)
    (hs : 2 ≤ (ThreeOwnerSixRow G y).card) :
    (MidFiveSlots G y).card ≤ 1 := by
  classical
  by_contra hbad
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (MidFiveSlots G y).card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card < (MidFiveSlots G y).card by simp; omega)
  have huv : u ≠ v := fun h => hvn (by simp [h])
  have dy := (mem_filter.mp hy).2
  have huF := (mem_filter.mp hu).1
  have hvF := (mem_filter.mp hv).1
  obtain ⟨eyu,du⟩ := (mem_fullNeighbours G y u).1 huF
  obtain ⟨eyv,dv⟩ := (mem_fullNeighbours G y v).1 hvF
  have hu3 := (mem_filter.mp hu).2.1
  have hv3 := (mem_filter.mp hv).2.1
  have huL := (mem_lowHits G u y).2 ⟨eyu.symm,by omega⟩
  have hvL := (mem_lowHits G v y).2 ⟨eyv.symm,by omega⟩
  let U := (lowHits G u).erase y
  let W := (lowHits G v).erase y
  have hU : U.card=2 := by dsimp [U]; rw [card_erase_of_mem huL,hu3]
  have hW : W.card=2 := by dsimp [W]; rw [card_erase_of_mem hvL,hv3]
  have hsub (w : V) (dw : G.degree w=7) (hw : (lowHits G w).card=3) :
      (lowHits G w).erase y ⊆ (FiveVertices G).erase y := by
    intro z hz
    exact mem_erase.mpr ⟨(mem_erase.mp hz).1,
      three_owner_large_low_subset hc hS dw (by omega) (mem_erase.mp hz).2⟩
  have hdis : Disjoint U W := by
    apply disjoint_left.mpr
    intro z hzU hzW
    have hzy := (mem_erase.mp hzU).1
    have hzA := (mem_erase.mp (hsub u du hu3 hzU)).2
    have dz := (mem_filter.mp hzA).2
    have hcap := three_owner_pair_strong_cap hc hS dy dz hzy.symm (hind y hy z hzA) (.inl hs)
    have hpair : ({u,v}:Finset V) ⊆ fullNeighbours G y ∩ fullNeighbours G z := by
      intro w hw
      rcases mem_insert.mp hw with hw | hw
      · subst w
        exact mem_inter.mpr ⟨huF,(mem_fullNeighbours G z u).2
          ⟨((mem_lowHits G u z).1 (mem_erase.mp hzU).2).1.symm,du⟩⟩
      · rw [mem_singleton] at hw
        subst w
        exact mem_inter.mpr ⟨hvF,(mem_fullNeighbours G z v).2
          ⟨((mem_lowHits G v z).1 (mem_erase.mp hzW).2).1.symm,dv⟩⟩
    have hh := card_le_card hpair
    rw [card_pair huv] at hh
    omega
  have h := card_le_card (union_subset (hsub u du hu3) (hsub v dv hv3))
  change (U ∪ W).card ≤ ((FiveVertices G).erase y).card at h
  rw [card_union_of_disjoint hdis,hU,hW,card_erase_of_mem hy,hA] at h
  omega

/-- Private-owner charge bounds, even if saturated supports exist elsewhere.
The one-private row theorem excludes the two-full possibility. -/
theorem high_count_private_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 4 ≤ (FiveVertices G).card) {y : V} (hy : y ∈ FiveVertices G)
    (hp : 0 < (PNeighbours G y).card) :
    (2/3:ℚ) ≤ clmzCharge G y ∧
      ((FiveVertices G).card = 4 → (5/6:ℚ) ≤ clmzCharge G y) := by
  classical
  have dy := (mem_filter.mp hy).2
  have hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4 :=
    fun v e d => r44c_no_tight45 G hc hS d dy e.symm
  have hiso : ∀ v, G.Adj y v → G.degree v ≠ 5 :=
    fun v e d => hind y hy v (mem_filter.mpr ⟨mem_univ _,d⟩) e
  have hp1 := high_count_private_row_le_one hc hS hind (by omega) hy
  have hf := five_full_count_ge_two_R41 hc dy
  have hf3 : 3 ≤ (fullNeighbours G y).card := by
    by_contra h
    have hh := five_two_full_two_receivers hc dy (by omega) hn4
    omega
  have hpart := r68_five_six_full_partition hc dy hn4 hiso
  change (fullNeighbours G y).card+(ThreeOwnerSixRow G y).card=5 at hpart
  have hpg := card_le_card (r64_P_subset_good hc dy)
  have hpQ : (1:ℚ) ≤ (PNeighbours G y).card := by exact_mod_cast hp
  have hgQ : (1:ℚ) ≤ (GoodFiveSlots G y).card := by
    exact_mod_cast (show 1 ≤ (GoodFiveSlots G y).card by omega)
  have hmQ : (0:ℚ) ≤ (MidFiveSlots G y).card := by positivity
  have hi := r43c_ordinary_five_identity hc hS dy hn4
  by_cases h5 : (fullNeighbours G y).card = 5
  · rw [h5] at hi
    norm_num at hi
    exact ⟨by linarith,fun _ => by linarith⟩
  have hgm := r65_nonsaturated_card hc dy (by omega)
  rw [r68_C_neighbours_empty (r67_C_empty_low_excess hc hS) y,card_empty,zero_add] at hgm
  have hgmQ : ((GoodFiveSlots G y).card:ℚ)+(MidFiveSlots G y).card =
      (fullNeighbours G y).card := by exact_mod_cast hgm
  have hfQ : (3:ℚ) ≤ (fullNeighbours G y).card := by exact_mod_cast hf3
  refine ⟨by linarith,?_⟩
  intro h4
  by_cases h3 : (fullNeighbours G y).card=3
  · have hmid := four_owner_double_six_mid_le_one hc hS h4 hind hy (by omega)
    have hmidQ : ((MidFiveSlots G y).card:ℚ) ≤ 1 := by exact_mod_cast hmid
    rw [h3] at hi hgmQ
    norm_num at hi hgmQ
    linarith
  · have hf4 : (4:ℚ) ≤ (fullNeighbours G y).card := by
      exact_mod_cast (show 4 ≤ (fullNeighbours G y).card by omega)
    linarith

/-- At least four independent owners allow at most one private
receiver in the entire graph. No no-Q4 premise is needed. -/
theorem high_count_total_private_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hA : 4 ≤ (FiveVertices G).card) : (ActualFiveReceivers G).card ≤ 1 := by
  classical
  by_contra hbad
  let P := ActualFiveReceivers G
  have hp2 : 2 ≤ P.card := by change 2 ≤ (ActualFiveReceivers G).card; omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card < P.card by simp; omega)
  have huv : u ≠ v := fun h => hvn (by simp [h])
  obtain ⟨_,du,x,dx,hux⟩ := mem_filter.mp (show u ∈ ActualFiveReceivers G from hu)
  obtain ⟨_,dv,y,dy,hvy⟩ := mem_filter.mp (show v ∈ ActualFiveReceivers G from hv)
  have hx : x ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,dx⟩
  have hy : y ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,dy⟩
  have e := ((mem_lowHits G u x).1 (by rw [hux]; simp)).1.symm
  have f := ((mem_lowHits G v y).1 (by rw [hvy]; simp)).1.symm
  have huP : u ∈ PNeighbours G x := mem_filter.mpr ⟨hu,e⟩
  have hvP : v ∈ PNeighbours G y := mem_filter.mpr ⟨hv,f⟩
  have hxy : x ≠ y := by
    intro he
    have hvx : v ∈ PNeighbours G x := he.symm ▸ hvP
    have hh := card_le_card (show ({u,v}:Finset V) ⊆ PNeighbours G x by
      intro w hw
      rcases mem_insert.mp hw with h | h
      · exact h.symm ▸ huP
      · rw [mem_singleton] at h
        exact h.symm ▸ hvx)
    rw [card_pair huv] at hh
    have hcap := high_count_private_row_le_one hc hS hind (by omega) hx
    omega
  let R := ((FiveVertices G).erase x).erase y
  have hy' : y ∈ (FiveVertices G).erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
  have hR : R.card+2=(FiveVertices G).card := by
    dsimp [R]
    rw [card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  have hs := sum_erase_add (FiveVertices G) (clmzCharge G) hx
  have ht := sum_erase_add ((FiveVertices G).erase x) (clmzCharge G) hy'
  change (∑ v ∈ R, clmzCharge G v)+clmzCharge G y =
    ∑ v ∈ (FiveVertices G).erase x, clmzCharge G v at ht
  have hrest := sum_le_sum (s:=R) (fun w hw =>
    r94_five_quarter hc hS (mem_filter.mp (mem_erase.mp (mem_erase.mp hw).2).2).2)
  simp only [sum_const,nsmul_eq_mul] at hrest
  have hX := high_count_private_charge hc hS hind hA hx (card_pos.mpr ⟨u,huP⟩)
  have hY := high_count_private_charge hc hS hind hA hy (card_pos.mpr ⟨v,hvP⟩)
  have hb := r97_exact_ordinary_budget hc hS
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hn : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  by_cases ha4 : (FiveVertices G).card=4
  · have hX' := hX.2 ha4
    have hY' := hY.2 ha4
    have hRq : (2:ℚ) ≤ R.card := by exact_mod_cast (show 2 ≤ R.card by omega)
    linarith
  · have hRq : (3:ℚ) ≤ R.card := by exact_mod_cast (show 3 ≤ R.card by omega)
    linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.four_owner_double_six_mid_le_one
#print axioms Main7A2.Lean1R143.high_count_private_charge
#print axioms Main7A2.Lean1R143.high_count_total_private_le_one
