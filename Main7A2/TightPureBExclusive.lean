import Main7A2.TightLongPhysical
open Main7 Finset
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- In the pure degree domain, a clean full neighbour of a B centre
has that centre as its sole special neighbour. -/
theorem pure_B_exclusive (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {w y : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (eyw : G.Adj y w) (hyB : y ∈ clmzB G) :
    specialHits G w = 1 := by
  classical
  obtain ⟨hy,x,eyx,hx⟩ := (mem_clmzB G y).1 hyB
  have hP : parentSet G = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨t,ht,_⟩ := (mem_parentSet G a).1 ha
    rcases hd t with h | h | h <;> omega
  have hA : allParentHits G w = ∅ := by rw [allParentHits_eq_filter,hP]; simp
  have hB : (clmzB G).filter (G.Adj w) = {y} := by
    ext q
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hq,e⟩
      by_contra hn
      have hq7 := B_clean_donor_other_full hc hx hy eyx.symm hw hL eyw e hn
      have hq6 := ((mem_clmzB G q).1 hq).1
      omega
    · intro he
      subst q
      exact ⟨hyB,eyw.symm⟩
  have hC : (clmzC G).filter (G.Adj w) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    obtain ⟨hq7,u,v,huv,equ,hu,eqv,hv⟩ := (mem_clmzC G q).1 hqC
    have hv3 : G.degree v = 3 := by rcases hd v with h | h | h <;> omega
    have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
    have hxq : x ≠ q := by intro h; rw [h,hq7] at hx; omega
    have hyq : y ≠ q := by intro h; rw [h,hq7] at hy; omega
    have bad (t : V) (ht : G.degree t = 3) (eqt : G.Adj q t) (hxt : x ≠ t) : False := by
      have hyt : y ≠ t := by intro h; rw [← h,hy] at ht; omega
      have hwt : w ≠ t := by intro h; rw [← h,hw] at ht; omega
      have hb := critical_tight_five_path_degree_ge hc eyx.symm (by omega) (by omega)
        eyw ewq eqt hxw hxq hxt hyq hyt hwt
      omega
    by_cases hxu : x = u
    · exact bad v hv3 eqv (hxu.trans_ne huv)
    · exact bad u hu equ hxu
  simp [specialHits,hA,hB,hC]

end Main7A2.AuditSpecial
