import Main7A2.AuditR62C5OwnerBudget
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each C5 centre meets at most one private five support.
This uses the physical remote-support theorem, not a slot estimate. -/
theorem r62_C5_P_neighbour_unique (hc : SevenCritical G) (h5 : AllC5 G)
    {y : V} (hy : y ∈ clmzC G) :
    ((ActualFiveReceivers G).filter (G.Adj y)).card ≤ 1 := by
  classical
  obtain ⟨x,s,hx,hs,e,f⟩ := h5 y hy
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  apply card_le_one.mpr
  intro w hw u hu
  obtain ⟨hwP,eyw⟩ := mem_filter.mp hw
  obtain ⟨huP,eyu⟩ := mem_filter.mp hu
  obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hwP
  obtain ⟨_,hu7,t,ht,hL'⟩ := mem_filter.mp huP
  have hwz : z ∈ lowHits G w := by rw [hL]; simp
  have hut : t ∈ lowHits G u := by rw [hL']; simp
  have ewz := ((mem_lowHits G w z).1 hwz).1
  have eut := ((mem_lowHits G u t).1 hut).1
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  have hxu : x ≠ u := by intro h; rw [h,hu7] at hx; omega
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hxt : x ≠ t := by intro h; rw [h,ht] at hx; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy7; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy7; omega
  have hws : w ≠ s := by intro h; rw [h,hs] at hw7; omega
  have hus : u ≠ s := by intro h; rw [h,hs] at hu7; omega
  exact C5_remote_support_unique hc e hx hy7 hs hsx (by omega) hxw hxz hyz
    (by omega) hxu hxt hyt hws hus f eyw ewz.symm eyu eut.symm

theorem r62_two_clean_C5_P_exact (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) {y : V} (hy : y ∈ clmzC G) :
    ((ActualFiveReceivers G).filter (G.Adj y)).card = 1 := by
  classical
  have hle := r62_C5_P_neighbour_unique hc h5 hy
  have h := C5_actual_receivers_ge_three hc h5 hy
  rw [Main7A2.r35c_neighboursIn_card] at h
  rw [filter_union] at h
  have h1 := card_union_le ((ActualClean G).filter (G.Adj y))
    ((ActualFiveReceivers G).filter (G.Adj y))
  have h2 := card_filter_le (ActualClean G) (G.Adj y)
  omega

theorem r62_two_clean_C_P_edges (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) :
    edgesBetween G (clmzC G) (ActualFiveReceivers G) = ((clmzC G).card : ℤ) := by
  classical
  unfold edgesBetween
  have h (y : V) (hy : y ∈ clmzC G) :
      neighboursIn G (ActualFiveReceivers G) y = 1 := by
    rw [Main7A2.r35c_neighboursIn_card,r62_two_clean_C5_P_exact hc h5 hz hy]
    norm_num
  rw [sum_congr rfl h]
  simp

/-- When only one private five receiver exists, its five owner
cannot own any C centre in the two-clean branch. -/
theorem r62_single_P_owner_no_C (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) (hp : (ActualFiveReceivers G).card = 1)
    {w t : V} (hw : w ∈ ActualFiveReceivers G) (ht : G.degree t = 5)
    (hwt : G.Adj w t) : CNeighbours G t = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hyC,ety⟩ := mem_filter.mp hy
  have he := r62_two_clean_C5_P_exact hc h5 hz hyC
  obtain ⟨u,hu⟩ := card_pos.mp
    (show 0 < ((ActualFiveReceivers G).filter (G.Adj y)).card by omega)
  obtain ⟨huP,eyu⟩ := mem_filter.mp hu
  have hwu := card_le_one.mp (by omega : (ActualFiveReceivers G).card ≤ 1) w hw u huP
  subst u
  obtain ⟨x,s,hx,hs,exy,eys⟩ := h5 y hyC
  have hy7 := ((mem_clmzC G y).1 hyC).1
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hpair := special_lowHits_pair hc exy hx hy7 (by omega) hsx eys
  have hm := (mem_lowHits G y t).2 ⟨ety.symm,by omega⟩
  rw [hpair] at hm
  simp only [mem_insert,mem_singleton] at hm
  have hts := hm.resolve_left (fun h => by rw [h,hx] at ht; omega)
  subst s
  have hw7 := (mem_filter.mp hw).2.1
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  exact second_low_no_common_le_five hc exy hx hy7 (by omega) hsx
    eys eyu hwt.symm hxw

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62_C5_P_neighbour_unique
#print axioms Main7A2.AuditSpecial.r62_two_clean_C5_P_exact
#print axioms Main7A2.AuditSpecial.r62_two_clean_C_P_edges
#print axioms Main7A2.AuditSpecial.r62_single_P_owner_no_C
