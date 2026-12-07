import Main7A2.AuditR64FiveSaturatedNormalize
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Saturated five-supports force every neighbour of their owner
to be full. This gives the ordinary-region saturation theorem
without a new Kierstead-broom assumption. -/
theorem r64_saturated_five_all_full (hc : SevenCritical G)
    {y w : V} (hy : G.degree y = 5) (hw : w ∈ fullNeighbours G y)
    (hsat : 4 ≤ (lowHits G w).card) :
    ∀ x, G.Adj y x → G.degree x = 7 := by
  classical
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hyL := (mem_lowHits G w y).2 ⟨eyw.symm,by omega⟩
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y} : Finset V).card < (lowHits G w).card by simp; omega)
  have hay : a ≠ y := fun h => han (by simp [h])
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,a} : Finset V).card < (lowHits G w).card by rw [card_pair hay.symm]; omega)
  have hby : b ≠ y := fun h => hbn (by simp [h])
  have hba : b ≠ a := fun h => hbn (by simp [h])
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({y,a,b} : Finset V).card < (lowHits G w).card by
      have h := card_insert_le y ({a,b} : Finset V)
      rw [card_pair hba.symm] at h
      omega)
  have hdy : d ≠ y := fun h => hdn (by simp [h])
  have hda : d ≠ a := fun h => hdn (by simp [h])
  have hdb : d ≠ b := fun h => hdn (by simp [h])
  obtain ⟨ewa,hda'⟩ := (mem_lowHits G w a).1 ha
  obtain ⟨ewb,hdb'⟩ := (mem_lowHits G w b).1 hb
  obtain ⟨ewd,hdd⟩ := (mem_lowHits G w d).1 hd
  let R : FiveSaturation G w y a b d :=
    ⟨eyw.symm,hw7,hy,hda',hdb',hdd,hba.symm,hda.symm,hdb.symm,
      fanRoot_spoke_iff.mpr ⟨ewa,hay⟩,fanRoot_spoke_iff.mpr ⟨ewb,hby⟩,
      fanRoot_spoke_iff.mpr ⟨ewd,hdy⟩⟩
  intro x ex
  by_contra hn
  have hxmax := hc.max_degree_le x
  have hsum := critical_adj_degree_sum G hc ex
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hn; exact hn rfl
  by_cases hx4 : G.degree x = 4
  · have hs := tight_support_low_subset G hc ex.symm (by omega) (by omega) eyw hxw.symm
    have h := card_le_card hs
    rw [card_pair ex.ne.symm] at h
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  let f := (fanRoot_adj_of_ne ex.symm hxw ex.ne.symm).symm
  obtain ⟨ψ,hmiss⟩ := R.prepare_any_stem hc φ f
  obtain ⟨ρ,_,_,_,_,hfill,hxmiss⟩ := quartic_move_root ψ R.edge f hmiss
  have g : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have hret : ρ.colour g ∉ commonPresent ρ := by
    intro h
    exact (mem_filter.mp h).2.1 (by rw [hfill g]; exact hxmiss)
  by_cases hx5 : G.degree x = 5
  · obtain ⟨c,hpx,hpy⟩ := five_five_shared_colour hc ex.symm hx5 hy ρ
    have hcR : c ∈ commonPresent ρ := mem_filter.mpr ⟨mem_univ _,hpx,hpy⟩
    have hnc : ρ.colour g ≠ c := fun h => hret (h.symm ▸ hcR)
    have h := five_five_retained_lowHits_le_three hc ex.symm hx5 hy hxw g.ne ρ c hpx hpy g hnc
    omega
  have hx6 : G.degree x = 6 := by omega
  have h := five_six_retained_support_le_three hc ex.symm hx6 hy hxw ρ g hret
  omega

theorem r64_single_P_three_saturated (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1) (hk : (clmzC G).card = 3)
    {w y : V} (hw : w ∈ ActualFiveReceivers G) (hy : G.degree y = 5) (e : G.Adj w y) : False := by
  classical
  obtain ⟨hf,hgood,hmid,_⟩ := r64_two_clean_single_P_three hc hS hz hp hk hw hy e
  have hC := r62_single_P_owner_no_C hc (all_C5_low_excess hc hS) hz hp hw hy e
  obtain ⟨u,hu,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (GoodFiveSlots G y).card < (fullNeighbours G y).card by omega)
  have hnC : u ∉ clmzC G := by
    intro h
    have hm : u ∈ CNeighbours G y := mem_filter.mpr ⟨h,((mem_fullNeighbours G y u).1 hu).1⟩
    rw [hC] at hm
    simp at hm
  have h2 : ¬ (lowHits G u).card ≤ 2 := fun h => hn (mem_filter.mpr ⟨hu,h,hnC⟩)
  have h3 : (lowHits G u).card ≠ 3 := by
    intro h
    have hm : u ∈ MidFiveSlots G y := mem_filter.mpr ⟨hu,h,hnC⟩
    have hpos := card_pos.mpr (show (MidFiveSlots G y).Nonempty from ⟨u,hm⟩)
    omega
  have hall := r64_saturated_five_all_full hc hy hu (by omega)
  have he : fullNeighbours G y = G.neighborFinset y := by
    ext x
    constructor
    · intro hx
      exact (G.mem_neighborFinset y x).2 ((mem_fullNeighbours G y x).1 hx).1
    · intro hx
      have eyx := (G.mem_neighborFinset y x).1 hx
      exact (mem_fullNeighbours G y x).2 ⟨eyx,hall x eyx⟩
  rw [he,SimpleGraph.card_neighborFinset_eq_degree,hy] at hf
  omega

theorem r64_two_clean_single_P_three_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hp : (ActualFiveReceivers G).card = 1) (hk : (clmzC G).card = 3) : False := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (ActualFiveReceivers G).card by omega)
  obtain ⟨_,_,y,hy,hL⟩ := mem_filter.mp hw
  have hm : y ∈ lowHits G w := by rw [hL]; simp
  exact r64_single_P_three_saturated hc hS hz hp hk hw hy ((mem_lowHits G w y).1 hm).1

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r64_saturated_five_all_full
#print axioms Main7A2.AuditSpecial.r64_single_P_three_saturated
#print axioms Main7A2.AuditSpecial.r64_two_clean_single_P_three_impossible
