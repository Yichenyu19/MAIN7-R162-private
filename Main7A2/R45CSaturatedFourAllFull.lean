import Main7A2.R44CTight45Closed
import Main7A2.AuditR68CoupledOrdinaryBudget
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A saturated quartic support admits a physical root migration
to any other stem. A six-root would force two distinct low legs
of the saturated support to use the same common colour. -/
theorem r45c_saturated_four_no_six (hc : SevenCritical G)
    {w y : V} (hy : G.degree y = 4) (hw : w ∈ fullNeighbours G y)
    (hsat : 3 ≤ (lowHits G w).card) :
    ∀ x, G.Adj y x → G.degree x ≠ 6 := by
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
  intro x ex hx6
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx6; omega
  have hxs : x ≠ s := by intro h; rw [← h,hx6] at hds; omega
  have hxt : x ≠ t := by intro h; rw [← h,hx6] at hdt; omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour S.edge
  let f := (fanRoot_adj_of_ne ex.symm hxw ex.ne.symm).symm
  obtain ⟨ψ,hret⟩ := S.r39c_stem_can_be_retained hc φ f
  have hmiss : ψ.Missing w (ψ.colour f) := by
    by_contra h
    exact hret (mem_filter.mpr ⟨mem_univ _,h,fun h => h f rfl⟩)
  obtain ⟨ρ,_,_,_,_,hfill,hxmiss⟩ := quartic_move_root ψ S.edge f hmiss
  let R : FourSixRoot G x y := ⟨ex.symm,hx6,hy⟩
  obtain ⟨c,hcR⟩ := R.common_singleton hc ρ
  have hc' : c ∈ commonPresent ρ := by rw [hcR]; simp
  let g : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have hg : ρ.colour g ≠ c := by
    intro h
    exact (mem_filter.mp hc').2.1 (by rw [← h,hfill g]; exact hxmiss)
  let a := fanRoot_adj_of_ne ews hxw.symm eyw.ne.symm
  let b := fanRoot_adj_of_ne ewt hxw.symm eyw.ne.symm
  have ha := R.retained_leg hc hxw hxs hsy.symm hds ρ hc' g a hg
  have hb := R.retained_leg hc hxw hxt hty.symm hdt ρ hc' g b hg
  exact ρ.proper a b hts.symm (ha.trans hb.symm)

theorem r45c_saturated_four_all_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    {w y : V} (hy : G.degree y = 4) (hw : w ∈ fullNeighbours G y)
    (hsat : 3 ≤ (lowHits G w).card) :
    ∀ x, G.Adj y x → G.degree x = 7 := by
  intro x ex
  have hsum := critical_adj_degree_sum G hc ex
  have hmax := hc.max_degree_le x
  have hn5 : G.degree x ≠ 5 := fun h => r44c_no_tight45 G hc hS hy h ex
  have hn6 := r45c_saturated_four_no_six hc hy hw hsat x ex
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r45c_saturated_four_no_six
#print axioms Main7A2.AuditSpecial.r45c_saturated_four_all_full
