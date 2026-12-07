import Main7A2.AuditR62SinglePReduction
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def SomeNonprivateFiveAt (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  ∃ w ∈ fullNeighbours G y, lowHits G w ≠ {y}

theorem protected_all_private (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t) (T : TwoSixTable R) :
    ¬ SomeNonprivateFiveAt G y := by
  rintro ⟨w,hw,hn⟩
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G y w).1 hw
  have hwx : w ≠ x := by intro h; rw [h,R.dx] at h7; omega
  have f := (fanRoot_adj_of_ne e.symm hwx e.ne.symm).symm
  exact hn (T.support_private hc f h7)

/-- A nonprivate full support forces both six stems to be common
in every true table, not merely when all full supports are nonprivate. -/
theorem someNonprivate_six_stem_common (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : SomeNonprivateFiveAt G y) : φ.colour R.stemS ∈ commonPresent φ := by
  classical
  by_contra hs
  have ht : φ.colour R.stemT ∈ commonPresent φ := by
    by_contra hn
    exact protected_all_private hc R ⟨φ,hs,hn⟩ hu
  obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
  have hsa : φ.Missing s a := by
    have h : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp h).2
  have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx φ R.stemS hs hsa
  have hab : a ≠ φ.colour R.stemT := by
    intro h
    obtain ⟨R',⟨T⟩⟩ := five_six_migrate_protected hc R φ hs (h ▸ hsa)
    exact protected_all_private hc R' T hu
  obtain ⟨w,hw,hn⟩ := hu
  obtain ⟨eyw,hw7⟩ := (mem_fullNeighbours G y w).1 hw
  have hwx : w ≠ x := by intro h; rw [h,R.dx] at hw7; omega
  have hwt : w ≠ t := by intro h; rw [h,R.dt] at hw7; omega
  have f := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
  apply hn
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hzx : z ≠ x := by intro h; rw [h,R.dx] at hz5; omega
    have hzs : z ≠ s := by intro h; rw [h,R.ds] at hz5; omega
    have g := fanRoot_adj_of_ne ewz.symm hzx hzy
    by_cases hf : φ.colour f ∈ commonPresent φ
    · let T : CommonArmTable R a := ⟨φ,hs,hsa,haR,ht,hab⟩
      change φ.colour f ∈ commonPresent T.col at hf
      rw [T.palette hc] at hf
      simp only [mem_insert,mem_singleton] at hf
      have hfa := hf.resolve_right (φ.proper f R.stemT hwt)
      exact T.common_stem_no_remote hc hzx hzy hzs hz5 f g hfa
    · have hgR := five_six_one_retained_six_no_double_arm hc R.edge R.dx R.dy
        hwx.symm hzx.symm (Ne.symm hzy) hz5 R.ds R.sx φ f g.symm R.stemS hf hs
      have hga := five_six_one_retained_leg_ne hc R.edge R.dx R.dy
        hwx.symm hzx.symm (Ne.symm hzy) hz5 R.ds R.sx φ f g.symm R.stemS hf hs hsa
      have hcard := commonPresent_card hc R.edge φ
      rw [R.dx,R.dy] at hcard
      have h1 : ((commonPresent φ).erase a).card ≤ 1 := by rw [card_erase_of_mem haR]; omega
      have hg : φ.colour g.symm = φ.colour R.stemT :=
        card_le_one.mp h1 _ (mem_erase.mpr ⟨hga,hgR⟩) _ (mem_erase.mpr ⟨hab.symm,ht⟩)
      exact five_six_common_leaf_no_remote_leg hc R hwx.symm hzx.symm (Ne.symm hzy) hz5 φ f g.symm hf hs hg
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨eyw.symm,by rw [R.dy]⟩

theorem someNonprivate_six_common_palette (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : SomeNonprivateFiveAt G y) :
    commonPresent φ = {φ.colour R.stemS,φ.colour R.stemT} := by
  classical
  have hs := someNonprivate_six_stem_common hc R φ hu
  have ht := someNonprivate_six_stem_common hc R.flip φ hu
  have hne := φ.proper R.stemS R.stemT R.st
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  symm
  apply eq_of_subset_of_card_le
  · intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hs
    · exact ht
  · rw [card_pair hne]
    omega

/-- Every missing colour at the six root locks to either common
stem in the unpaid branch, by R50, without any extra leaf premise. -/
theorem someNonprivate_both_common_root_link (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : SomeNonprivateFiveAt G y) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour R.stemS)).Reachable x y := by
  classical
  by_contra hn
  let a := φ.colour R.stemS
  let ψ := φ.kempeSwap m a x
  have hxa : ψ.Missing x a :=
    (φ.missing_kempeSwap m a a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol : ψ.colour R.stemS = a :=
    φ.kempeSwap_colour_of_not_reachable m a R.stemS hn
  exact (mem_filter.mp (someNonprivate_six_stem_common hc R ψ hu)).2.1
    (hcol.symm ▸ hxa)


end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.protected_all_private
#print axioms Main7A2.AuditSpecial.someNonprivate_six_stem_common
#print axioms Main7A2.AuditSpecial.someNonprivate_six_common_palette
#print axioms Main7A2.AuditSpecial.someNonprivate_both_common_root_link
