import Main7A2.AuditQuarticSaturatedTerminal
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A saturated support at an all-full quartic forces an actual
private support among the other three neighbours. -/
theorem four_saturated_forces_private (hc : SevenCritical G)
    {w y : V} (hy : G.degree y = 4) (hw : w ∈ fullNeighbours G y)
    (hall : ∀ v, G.Adj y v → G.degree v = 7)
    (hsat : 3 ≤ (lowHits G w).card) :
    (PrivateFourSlots G y).Nonempty := by
  classical
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  obtain ⟨s,hs,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset V).card < (lowHits G w).card by simp; omega)
  have hsy : s ≠ y := fun h => hsn (by simp [h])
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,s} : Finset V).card < (lowHits G w).card by rw [card_pair hsy.symm]; omega)
  have hty : t ≠ y := fun h => htn (by simp [h])
  have hts : t ≠ s := fun h => htn (by simp [h])
  obtain ⟨ews,hds⟩ := (mem_lowHits G w s).1 hs
  obtain ⟨ewt,hdt⟩ := (mem_lowHits G w t).1 ht
  let S : QuarticSaturation G w y s t :=
    ⟨eyw.symm,hw7,hy,hds,hdt,hts.symm,
      fanRoot_spoke_iff.mpr ⟨ews,hsy⟩,fanRoot_spoke_iff.mpr ⟨ewt,hty⟩⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour eyw.symm
  obtain ⟨b,hb⟩ := S.root_missing_singleton φ
  have hwb : φ.Missing w b := by
    have h : b ∈ φ.retainedMissing univ w := by rw [hb]; simp
    exact (mem_filter.mp h).2
  have hby : ¬ φ.Missing y b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b hwb h⟩
  obtain ⟨u,f,hf⟩ := φ.exists_colour_of_not_missing hby
  have huw : u ≠ w := by
    intro h
    subst u
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := w))
  have eyu := (fanRoot_adj_iff.mp f).1
  have hu7 := hall u eyu
  have hfr : φ.colour f ∉ commonPresent φ := by
    rw [hf]
    exact fun h => (mem_filter.mp h).2.1 hwb
  have hpriv : lowHits G u = {y} := by
    by_contra hn
    obtain ⟨z,hzy,euz,hz⟩ := quartic_nonprivate_has_remote hy eyu hn
    have hwz : w ≠ z := by intro h; rw [← h,hw7] at hz; omega
    have g := fanRoot_adj_of_ne euz huw eyu.ne.symm
    exact S.retained_full_no_low_leg hc huw.symm hu7 hwz hzy.symm hz φ f g hfr
  exact ⟨u,mem_filter.mpr ⟨(mem_fullNeighbours G y u).2 ⟨eyu,hu7⟩,by simp [hpriv]⟩⟩

/-- Every quartic vertex in a genuine seven-critical graph has
nonnegative CLMZ charge; no colour-table or global premise. -/
theorem four_charge_nonneg (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4) : 0 ≤ clmzCharge G y := by
  classical
  by_cases h5 : ∃ v, G.Adj y v ∧ G.degree v = 5
  · obtain ⟨v,e,hv⟩ := h5
    exact tight_45_four_nonneg G hc hy hv e
  by_cases h6 : ∃ v, G.Adj y v ∧ G.degree v = 6
  · obtain ⟨v,e,hv⟩ := h6
    exact four_six_nonneg hc (show FourSixRoot G v y from ⟨e.symm,hv,hy⟩)
  have hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5 := fun v e h => h5 ⟨v,e,h⟩
  have hall : ∀ v, G.Adj y v → G.degree v = 7 := by
    intro v e
    have hsum := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le v
    have hv5 := hn5 v e
    have hv6 : G.degree v ≠ 6 := fun h => h6 ⟨v,e,h⟩
    omega
  have he : fullNeighbours G y = G.neighborFinset y := by
    ext v
    constructor
    · intro hv
      exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 hv).1
    · intro hv
      have e := (G.mem_neighborFinset y v).1 hv
      exact (mem_fullNeighbours G y v).2 ⟨e,hall v e⟩
  have hf : (fullNeighbours G y).card = 4 := by
    rw [he,SimpleGraph.card_neighborFinset_eq_degree,hy]
  apply four_all_full_nonneg_of_private_or_unsaturated hc hy hf hn5
  by_cases h : ∃ w ∈ fullNeighbours G y, 3 ≤ (lowHits G w).card
  · obtain ⟨w,hw,hsat⟩ := h
    exact .inl (four_saturated_forces_private hc hy hw hall hsat)
  · exact .inr (fun w hw => by
      have hn : ¬ 3 ≤ (lowHits G w).card := fun hh => h ⟨w,hw,hh⟩
      omega)

theorem C5_two_clean_budget_closed (hc : SevenCritical G) (h5 : AllC5 G)
    (hA : parentSet G = ∅) (hB : clmzB G = ∅) (hS : defectSum G ≤ 2)
    (hz : (ActualClean G).card = 2) :
    2 * (ActualFiveReceivers G).card ≤ (clmzC G).card :=
  C5_two_clean_budget_of_four hc h5 hA hB hS hz (fun _ hv => four_charge_nonneg hc hv)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.four_saturated_forces_private
#print axioms Main7A2.AuditSpecial.four_charge_nonneg
#print axioms Main7A2.AuditSpecial.C5_two_clean_budget_closed
