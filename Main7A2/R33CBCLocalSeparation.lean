import Main7A2.R22CDonorSeparation
import Main7A2.AuditSpecialBRealDonors
import Main7A2.TightLongPhysical

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- B and C cannot share their cubic neighbour, including outside the
pure degree domain. Reverse the tight 3--6 root. -/
theorem B_C_no_common_cubic (hc : SevenCritical G)
    {x y q z : V} (hx : G.degree x = 3) (hy : G.degree y = 6)
    (hq : G.degree q = 7) (hz : G.degree z ≤ 5) (hxz : x ≠ z)
    (exy : G.Adj x y) (exq : G.Adj x q) (eqz : G.Adj q z) : False := by
  have hyq : y ≠ q := by intro h; rw [h,hq] at hy; omega
  have hyz : y ≠ z := by intro h; rw [← h,hy] at hz; omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour exy.symm
  have h := tight_path_full_of_second_nonfull hc.no_seven_colour exy.symm
    (by omega) (by omega) hyq hyz hxz exq eqz.symm φ
  omega

/-- Real B--C separation for arbitrary degree domains. -/
theorem full_no_B_C (hc : SevenCritical G)
    {w y q : V} (hw : G.degree w = 7) (hyB : y ∈ clmzB G)
    (hqC : q ∈ clmzC G) (ewy : G.Adj w y) (ewq : G.Adj w q) : False := by
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  obtain ⟨hq,t,z,htz,eqt,ht,eqz,hz⟩ := (mem_clmzC G q).1 hqC
  by_cases hxt : x = t
  · subst t
    exact B_C_no_common_cubic hc hx hy hq hz htz eyx.symm eqt.symm eqz
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have hxq : x ≠ q := by intro h; rw [h,hq] at hx; omega
  have hyq : y ≠ q := by intro h; rw [h,hq] at hy; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy; omega
  have hwt : w ≠ t := by intro h; rw [h,ht] at hw; omega
  have h := critical_tight_five_path_degree_ge hc eyx.symm (by omega)
    (by omega) ewy.symm ewq eqt hxw hxq hxt hyq hyt hwt
  omega

/-- Any clean full B/C support is not an A donor. -/
theorem clean_special_no_A (hc : SevenCritical G)
    {w y : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hy : y ∈ clmzB G ∨ y ∈ clmzC G) (ewy : G.Adj w y) :
    allParentHits G w = ∅ := by
  classical
  rw [allParentHits_eq_filter]
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨haA,ewa⟩ := mem_filter.mp ha
  have hnT : w ∉ twoSet G := by
    intro h
    have ht := (mem_twoSet G w).1 h
    omega
  have hnP : w ∉ parentSet G := by
    intro h
    obtain ⟨x,hx,exw⟩ := (mem_parentSet G w).1 h
    have hm : x ∈ lowHits G w := (mem_lowHits G w x).2 ⟨exw.symm,by omega⟩
    have hp := card_pos.mpr (show (lowHits G w).Nonempty from ⟨x,hm⟩)
    omega
  have hd : w ∈ donorSet G := (mem_donorSet G w).2 ⟨hnT,hnP,a,haA,ewa⟩
  have hsep := NearOrbit.r22c_donor_special_separation hc w hd y ewy
  exact hy.elim hsep.1 hsep.2

theorem clean_B_local_one (hc : SevenCritical G)
    {w y : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hy : y ∈ clmzB G) (ewy : G.Adj w y) : specialHits G w = 1 := by
  classical
  have hA := clean_special_no_A hc hw hL (Or.inl hy) ewy
  have hB : (clmzB G).filter (G.Adj w) = {y} := by
    ext q
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hq,e⟩
      exact clean_B_unique hc hw hL hy hq ewy e
    · intro h
      subst q
      exact ⟨hy,ewy⟩
  have hC : (clmzC G).filter (G.Adj w) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqC,e⟩ := mem_filter.mp hq
    exact full_no_B_C hc hw hy hqC ewy e
  simp [specialHits,hA,hB,hC]

theorem clean_C_no_B (hc : SevenCritical G)
    {w y : V} (hw : G.degree w = 7)
    (hy : y ∈ clmzC G) (ewy : G.Adj w y) :
    (clmzB G).filter (G.Adj w) = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqB,e⟩ := mem_filter.mp hq
  exact full_no_B_C hc hw hqB hy e ewy

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.full_no_B_C
#print axioms Main7A2.AuditSpecial.clean_B_local_one
#print axioms Main7A2.AuditSpecial.clean_C_no_B
