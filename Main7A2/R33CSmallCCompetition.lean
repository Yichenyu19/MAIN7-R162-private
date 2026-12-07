import Main7A2.R33CBCLocalSeparation
import Main7A2.R23CLongGateClosed

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any second C centre sharing a full support of a small C centre
must use its cubic as the cubic witness. -/
theorem small_C_competitor_cubic (hc : SevenCritical G)
    {x y z w q t : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hzlo : 3 ≤ G.degree z) (hzhi : G.degree z ≤ 4)
    (hw : G.degree w = 7) (hq : G.degree q = 7)
    (ht : G.degree t = 3) (hxz : x ≠ z) (hyq : y ≠ q)
    (exy : G.Adj x y) (eyz : G.Adj y z) (eyw : G.Adj y w)
    (ewq : G.Adj w q) (eqt : G.Adj q t) : t = x := by
  by_contra h
  exact NearOrbit.r23c_long_gate hc x y z w q t hx hy hw hq hzlo
    (by omega) (by omega) (by omega) (by omega) hxz (fun he => h he.symm) hyq
    exy eyz eyw ewq eqt

theorem small_C_hits_le_three (hc : SevenCritical G)
    {x y z w : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hzlo : 3 ≤ G.degree z) (hzhi : G.degree z ≤ 4)
    (hw : G.degree w = 7) (hxz : x ≠ z)
    (exy : G.Adj x y) (eyz : G.Adj y z) (eyw : G.Adj y w) :
    ((clmzC G).filter (G.Adj w)).card ≤ 3 := by
  classical
  have hsub : (clmzC G).filter (G.Adj w) ⊆ G.neighborFinset x := by
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    by_cases he : q = y
    · subst q
      exact (G.mem_neighborFinset x y).2 exy
    obtain ⟨hq7,t,v,htv,eqt,ht,eqv,hv⟩ := (mem_clmzC G q).1 hqC
    have htx := small_C_competitor_cubic hc hx hy hzlo hzhi hw hq7 ht hxz
      (fun h => he h.symm) exy eyz eyw ewq eqt
    exact (G.mem_neighborFinset x q).2 (htx ▸ eqt.symm)
  have h := card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree,hx] at h
  exact h

/-- Double cubic forces full local exclusivity, even with arbitrary
degrees elsewhere. -/
theorem double_cubic_C_hits_le_one (hc : SevenCritical G)
    {x y z w : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hz : G.degree z = 3) (hw : G.degree w = 7) (hxz : x ≠ z)
    (exy : G.Adj x y) (eyz : G.Adj y z) (eyw : G.Adj y w) :
    ((clmzC G).filter (G.Adj w)).card ≤ 1 := by
  classical
  have hsub : (clmzC G).filter (G.Adj w) ⊆ ({y} : Finset V) := by
    intro q hq
    obtain ⟨hqC,ewq⟩ := mem_filter.mp hq
    apply mem_singleton.mpr
    by_contra he
    obtain ⟨hq7,t,v,htv,eqt,ht,eqv,hv⟩ := (mem_clmzC G q).1 hqC
    have htx := small_C_competitor_cubic hc hx hy (by omega) (by omega)
      hw hq7 ht hxz (fun h => he h.symm) exy eyz eyw ewq eqt
    have htz := small_C_competitor_cubic hc hz hy (by omega) (by omega)
      hw hq7 ht hxz.symm (fun h => he h.symm) eyz.symm exy.symm eyw ewq eqt
    exact hxz (htx.symm.trans htz)
  exact (card_le_card hsub).trans (by simp)

theorem small_C_support_cap (hc : SevenCritical G)
    {x y z w : V} (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hzlo : 3 ≤ G.degree z) (hzhi : G.degree z ≤ 4)
    (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (hxz : x ≠ z) (exy : G.Adj x y) (eyz : G.Adj y z) (eyw : G.Adj y w) :
    specialHits G w ≤ if G.degree z = 3 then 1 else 3 := by
  classical
  have hC : y ∈ clmzC G := (mem_clmzC G y).2
    ⟨hy,x,z,hxz,exy.symm,hx,eyz,by omega⟩
  have hA := clean_special_no_A hc hw hL (Or.inr hC) eyw.symm
  have hB := clean_C_no_B hc hw hC eyw.symm
  unfold specialHits
  simp only [hA,hB,card_empty,zero_add]
  by_cases hz : G.degree z = 3
  · rw [if_pos hz]
    exact double_cubic_C_hits_le_one hc hx hy hz hw hxz exy eyz eyw
  · rw [if_neg hz]
    exact small_C_hits_le_three hc hx hy hzlo hzhi hw hxz exy eyz eyw

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.small_C_support_cap
