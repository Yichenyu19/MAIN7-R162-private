import Main7A2.AuditR59BFiveFiveLocks
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem FiveFiveRoot.arm_triple_missing_cover {x y : V} (R : FiveFiveRoot G x y)
    (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {c : Fin 7} (hcR : c ∈ commonPresent φ) {w u v z t r : V}
    (A : FiveFiveArm φ c w z) (B : FiveFiveArm φ c u t) (D : FiveFiveArm φ c v r)
    (hwu : w ≠ u) (hwv : w ≠ v) (huv : u ≠ v) :
    φ.retainedMissing univ z ∪ φ.retainedMissing univ t ∪
      φ.retainedMissing univ r = (univ : Finset (Fin 7)).erase c := by
  classical
  have hd := disjoint_union_left.mpr ⟨R.arm_missing_disjoint hc φ hcR A D hwv,
    R.arm_missing_disjoint hc φ hcR B D huv⟩
  have hsub := union_subset (union_subset (R.arm_missing_subset hc φ hcR A)
    (R.arm_missing_subset hc φ hcR B)) (R.arm_missing_subset hc φ hcR D)
  apply eq_of_subset_of_card_le hsub
  rw [card_union_of_disjoint hd,card_union_of_disjoint (R.arm_missing_disjoint hc φ hcR A B hwu),
    card_erase_of_mem (mem_univ c),card_univ,Fintype.card_fin]
  have ha := R.arm_missing_card φ A
  have hb := R.arm_missing_card φ B
  have hd' := R.arm_missing_card φ D
  have h1 := A.low
  have h2 := B.low
  have h3 := D.low
  omega

/-- The saturated three retained low arms occupy every noncommon
missing-colour slot. The second nonfull stem cannot use its own
required common colour in all true tables. -/
theorem B_equality_five_five_no_three_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≠ 3 := by
  classical
  intro hF
  let F := fullNeighbours G y
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hcard : (insert x F).card = 4 := by rw [card_insert_of_notMem hxF]; exact congrArg (· + 1) hF
  obtain ⟨s,hsN,hsnot⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert x F).card < (G.neighborFinset y).card by
      rw [hcard,SimpleGraph.card_neighborFinset_eq_degree,hy]; decide)
  have eys := (G.mem_neighborFinset y s).1 hsN
  have hsx : s ≠ x := fun h => hsnot (by simp [h])
  have hsF : s ∉ F := fun h => hsnot (mem_insert_of_mem h)
  have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G y s).2 ⟨eys,h⟩)
  have hs : G.degree s ≤ 6 := by have h := hc.max_degree_le s; omega
  let R : FiveFiveRoot G x y := ⟨e,hx,hy⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc e hx hy φ
  have hcR : c ∈ commonPresent φ := mem_filter.mpr ⟨mem_univ _,hpx,hpy⟩
  let l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have hl := B_equality_five_five_second_stem hc hS hb e hx hy hs hsx hF φ c hpx hpy l
  have hmid := B_equality_five_five_all_mid hc hS hb e hx hy hs hsx hF φ c hpx hpy l
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (fullNeighbours G y).card by omega)
  obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w} : Finset V).card < (fullNeighbours G y).card by simp [hF])
  have hwu : w ≠ u := fun h => hun (by simp [h])
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w,u} : Finset V).card < (fullNeighbours G y).card by rw [card_pair hwu,hF]; decide)
  have hwv : w ≠ v := fun h => hvn (by simp [h])
  have huv : u ≠ v := fun h => hvn (by simp [h])
  have arm (a : V) (ha : a ∈ fullNeighbours G y) :
      ∃ z, Nonempty (FiveFiveArm φ c a z) := by
    obtain ⟨hL,f,hf⟩ := hmid a ha
    have hbad : a ∉ GoodFiveSlots G y := by
      intro h
      have h2 := (mem_filter.mp h).2.1
      omega
    exact R.nongood_arm φ ha hbad f hf
  obtain ⟨z,⟨A⟩⟩ := arm w hw
  obtain ⟨t,⟨B⟩⟩ := arm u hu
  obtain ⟨r,⟨D⟩⟩ := arm v hv
  have hcover := R.arm_triple_missing_cover hc φ hcR A B D hwu hwv huv
  have hsm := φ.degree_add_fanMissing e s
  simp only [hsx,eys.ne.symm,or_self,ite_false,Nat.add_zero] at hsm
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ s).card by omega)
  have hms := (mem_filter.mp hm).2
  have hsc : ¬ φ.Missing s c := fun h => h l.symm ((φ.symmetric l.symm).trans hl)
  have hmc : m ≠ c := fun h => hsc (h ▸ hms)
  have hmem : m ∈ φ.retainedMissing univ z ∪ φ.retainedMissing univ t ∪
      φ.retainedMissing univ r := by rw [hcover]; simp [hmc]
  have conflict {a p : V} (ha : a ∈ fullNeighbours G y)
      (E : FiveFiveArm φ c a p) (hmp : φ.Missing p m) : False := by
    have ha7 := ((mem_fullNeighbours G y a).1 ha).2
    have j := five_five_retained_mid_common hc e hx hy ha7 φ c hpx hpy E.stem E.retained (hmid a ha).1
    have hleg := R.retained_leg hc E.hxw E.hxz E.hyz E.low φ hcR E.stem E.leg E.retained
    have hpc : ¬ φ.Missing p c := fun h => h E.leg.symm ((φ.symmetric E.leg.symm).trans hleg)
    have hsp : s ≠ p := by
      intro h
      subst p
      exact φ.proper l.symm E.leg.symm E.stem.ne
        ((φ.symmetric l.symm).trans (hl.trans (hleg.symm.trans (φ.symmetric E.leg.symm).symm)))
    have hys : (φ.twoColour m c).Reachable y s :=
      (show (φ.twoColour m c).Adj y s from ⟨l,.inr hl⟩).reachable
    rcases five_five_root_coverage hc e hx hy φ c hpx hpy m hmc with hmx | hmy
    · have hxy := B_equality_five_five_second_root_link hc hS hb e hx hy hs hsx hF φ c hpx hpy l hmx
      have hp := five_five_common_arm_link hc e hx hy E.hxw E.hxz E.hyz E.low φ c m
        hpx hpy E.stem j E.leg hmp (.inl rfl) hmx
      exact φ.three_kempe_ends_separate hsx.symm E.hxz hsp
        (NearOrbit.endpoint_of_missing_present φ hmx hpx)
        (NearOrbit.endpoint_of_missing_present φ hms hsc)
        (NearOrbit.endpoint_of_missing_present φ hmp hpc) (hxy.trans hys) hp.symm
    · have hp := five_five_common_arm_link hc e hx hy E.hxw E.hxz E.hyz E.low φ c m
        hpx hpy E.stem j E.leg hmp (.inr rfl) hmy
      exact φ.three_kempe_ends_separate eys.ne E.hyz hsp
        (NearOrbit.endpoint_of_missing_present φ hmy hpy)
        (NearOrbit.endpoint_of_missing_present φ hms hsc)
        (NearOrbit.endpoint_of_missing_present φ hmp hpc) hys hp.symm
  rcases mem_union.mp hmem with h | h
  · rcases mem_union.mp h with h | h
    · exact conflict hw A (mem_filter.mp h).2
    · exact conflict hu B (mem_filter.mp h).2
  · exact conflict hv D (mem_filter.mp h).2

theorem B_equality_no_five_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b x y : V} (hb : b ∈ clmzB G) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) : False := by
  have h := B_equality_five_four_types hc hS hb hy
  have h2 := B_equality_no_two_full hc hS hb hy
  have h3 := B_equality_five_five_no_three_full hc hS hb e hx hy
  have h4 := B_equality_five_five_no_four_full hc hS hb e hx hy
  dsimp only at h
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FiveFiveRoot.arm_triple_missing_cover
#print axioms Main7A2.AuditSpecial.B_equality_five_five_no_three_full
#print axioms Main7A2.AuditSpecial.B_equality_no_five_five
