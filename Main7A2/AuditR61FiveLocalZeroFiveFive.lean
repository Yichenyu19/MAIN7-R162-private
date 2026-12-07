import Main7A2.AuditR61FiveLocalZero
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem localZero_five_five_no_four_full (hc : SevenCritical G)
    {x y : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≠ 4 := by
  classical
  intro hF
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc e hx hy φ
  have h := five_five_retained_set_card hc e hx φ c
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((fullNeighbours G y).filter (fun w =>
    ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)).card by omega)
  obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
  have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
  have hxw : x ≠ w := by intro he; rw [he,hw7] at hx; omega
  have hL := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ c hpx hpy f hf
  have h4 := Z.four_full_saturated hc hy hF w hwF
  omega

/-- Retaining the second six stem would force at least two good supports
in the B equality region, contradicting its exact weighted capacity. -/
theorem localZero_five_five_second_stem (hc : SevenCritical G)
    {x y s : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) : φ.colour l = c := by
  classical
  by_cases hs5 : G.degree s ≤ 5
  · exact five_five_other_low_stem hc e hx hy hs5 hsx φ c hpx hpy l
  have hs6 : G.degree s = 6 := by omega
  by_contra hl
  let A := (fullNeighbours G y).filter (fun w =>
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c)
  have hA : 2 ≤ A.card := by
    have h := five_five_retained_set_card hc e hx φ c
    change (fullNeighbours G y).card ≤ A.card + 1 at h
    omega
  have hsub : A ⊆ GoodFiveSlots G y := by
    intro w hw
    obtain ⟨hwF,f,hf⟩ := mem_filter.mp hw
    have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
    have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
    have hL := five_five_six_retained_support_good hc e hx hy hxw f.ne hs6 φ c hpx hpy f hf l hl
    exact mem_filter.mpr ⟨hwF,hL,Z.noC w hwF⟩
  have h := card_le_card hsub
  have hsig := Z.signature
  omega

/-- The common stem of the second nonfull neighbour is a
universal physical lock, in every genuine rooted table. -/
theorem localZero_five_five_second_root_link (hc : SevenCritical G)
    {x y s : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m c).Reachable x y := by
  classical
  by_contra hsep
  have hl := localZero_five_five_second_stem hc Z e hx hy hs hsx hF φ c hpx hpy l
  let ψ := φ.kempeSwap m c x
  have hmissing : ψ.Missing x c :=
    (φ.missing_kempeSwap m c c x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol := φ.kempeSwap_colour_of_not_reachable m c l hsep
  obtain ⟨d,hdx,hdy⟩ := five_five_shared_colour hc e hx hy ψ
  have h := localZero_five_five_second_stem hc Z e hx hy hs hsx hF ψ d hdx hdy l
  have he : d = c := h.symm.trans (hcol.trans hl)
  exact hdx (he.symm ▸ hmissing)

theorem localZero_five_five_all_mid (hc : SevenCritical G)
    {x y s : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hs : G.degree s ≤ 6) (hsx : s ≠ x)
    (hF : (fullNeighbours G y).card = 3)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7)
    (hpx : ¬ φ.Missing x c) (hpy : ¬ φ.Missing y c)
    (l : (FanRoot G x y).Adj y s) :
    ∀ w ∈ fullNeighbours G y, (lowHits G w).card = 3 ∧
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c := by
  classical
  have hl := localZero_five_five_second_stem hc Z e hx hy hs hsx hF φ c hpx hpy l
  have hret (w : V) (hw : w ∈ fullNeighbours G y) :
      ∃ f : (FanRoot G x y).Adj y w, φ.colour f ≠ c := by
    obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [← h,hw7] at hx; omega
    have hws : w ≠ s := by intro h; rw [h] at hw7; omega
    have f := (fanRoot_adj_of_ne ew.symm hwx ew.ne.symm).symm
    exact ⟨f,fun h => φ.proper f l hws (h.trans hl.symm)⟩
  have he : GoodFiveSlots G y ∪ MidFiveSlots G y = fullNeighbours G y := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      obtain ⟨f,hf⟩ := hret w hw
      have hw7 := ((mem_fullNeighbours G y w).1 hw).2
      have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
      have hL := five_five_retained_lowHits_le_three hc e hx hy hxw f.ne φ c hpx hpy f hf
      have hnC : w ∉ clmzC G := Z.noC w hw
      by_cases h2 : (lowHits G w).card ≤ 2
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,h2,hnC⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega,hnC⟩)
  have hd : Disjoint (GoodFiveSlots G y) (MidFiveSlots G y) := by
    apply disjoint_left.mpr
    intro w hw hm
    have h1 := (mem_filter.mp hw).2.1
    have h2 := (mem_filter.mp hm).2.1
    omega
  have hcard := congrArg Finset.card he
  rw [card_union_of_disjoint hd] at hcard
  have hsig := Z.signature
  have hg : (GoodFiveSlots G y).card = 0 := by omega
  intro w hw
  have hmem : w ∈ GoodFiveSlots G y ∪ MidFiveSlots G y := he.symm ▸ hw
  have hm : w ∈ MidFiveSlots G y := (mem_union.mp hmem).resolve_left
    (fun h => by have hp := card_pos.mpr ⟨w,h⟩; omega)
  exact ⟨(mem_filter.mp hm).2.1,hret w hw⟩


theorem localZero_five_five_no_three_full (hc : SevenCritical G)
    {x y : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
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
  have hl := localZero_five_five_second_stem hc Z e hx hy hs hsx hF φ c hpx hpy l
  have hmid := localZero_five_five_all_mid hc Z e hx hy hs hsx hF φ c hpx hpy l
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
    · have hxy := localZero_five_five_second_root_link hc Z e hx hy hs hsx hF φ c hpx hpy l hmx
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

theorem localZero_no_five_five (hc : SevenCritical G)
    {x y : V} (Z : FiveLocalZero G y) (e : G.Adj x y)
    (hx : G.degree x = 5) (hy : G.degree y = 5) : False := by
  have h := Z.four_types hc hy
  have h2 := Z.no_two_full hc hy
  have h3 := localZero_five_five_no_three_full hc Z e hx hy
  have h4 := localZero_five_five_no_four_full hc Z e hx hy
  dsimp only at h
  omega


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.localZero_five_five_no_four_full
#print axioms Main7A2.AuditSpecial.localZero_five_five_second_stem
#print axioms Main7A2.AuditSpecial.localZero_five_five_second_root_link
#print axioms Main7A2.AuditSpecial.localZero_five_five_all_mid
#print axioms Main7A2.AuditSpecial.localZero_five_five_no_three_full
#print axioms Main7A2.AuditSpecial.localZero_no_five_five
