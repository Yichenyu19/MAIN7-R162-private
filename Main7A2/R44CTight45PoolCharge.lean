import Main7A2.R43COrdinaryCounting
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

def Tight45Pool (x y : V) : Finset V := fullNeighbours G x ∪ fullNeighbours G y

theorem r44c_tight45_pool_low_subset (hc : SevenCritical G)
    {x y w : V} (hx : G.degree x = 4) (hy : G.degree y = 5)
    (e : G.Adj x y) (hw : w ∈ Tight45Pool G x y) :
    G.degree w = 7 ∧ lowHits G w ⊆ {x,y} := by
  rcases mem_union.mp hw with hw | hw
  · obtain ⟨exw,h7⟩ := (mem_fullNeighbours G x w).1 hw
    have hwy : w ≠ y := by intro h; rw [h,hy] at h7; omega
    have h := tight_support_low_subset G hc e.symm (by omega) (by omega) exw hwy
    exact ⟨h7,by simpa [Finset.pair_comm] using h⟩
  · obtain ⟨eyw,h7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := by intro h; rw [h,hx] at h7; omega
    exact ⟨h7,tight_support_low_subset G hc e (by omega) (by omega) eyw hwx⟩

theorem r44c_tight45_pool_net (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y w : V} (hx : G.degree x = 4) (hy : G.degree y = 5)
    (e : G.Adj x y) (hw : w ∈ Tight45Pool G x y) :
    clmzNet G x w + clmzNet G y w = 1 := by
  classical
  obtain ⟨h7,hsub⟩ := r44c_tight45_pool_low_subset G hc hx hy e hw
  have hC := r67_C_empty_low_excess hc hS
  have heL : lowHits G w = ({x,y}:Finset V).filter (G.Adj w) := by
    ext a
    rw [mem_lowHits,mem_filter]
    constructor
    · intro h
      exact ⟨hsub ((mem_lowHits G w a).2 h),h.1⟩
    · intro h
      have hm := h.1
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl <;> exact ⟨h.2,by omega⟩
  have hsendx : clmzSend G x w = 0 := clmzSend_low_zero G (by omega : G.degree x ≤ 4)
  have hsendy : clmzSend G y w = 0 := by
    by_cases h : G.Adj y w <;> simp [clmzSend,h,hy,h7,hC]
  unfold clmzNet
  rw [hsendx,hsendy,sub_zero,sub_zero]
  by_cases ex : G.Adj w x <;> by_cases ey : G.Adj w y
  · rw [full_low_payment G hc h7 ex (.inl hx),full_low_payment G hc h7 ey (.inr hy)]
    have he : lowHits G w = {x,y} := by
      ext a
      rw [heL]
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · exact And.left
      · intro h
        rcases h with rfl | rfl <;> exact ⟨by simp,by assumption⟩
    have hL : (lowHits G w).card = 2 := by rw [he,card_pair e.ne]
    norm_num [hL]
  · rw [full_low_payment G hc h7 ex (.inl hx)]
    have he : lowHits G w = {x} := by
      ext a
      rw [heL]
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,ha⟩
        rcases h with rfl | rfl
        · rfl
        · exact False.elim (ey ha)
      · rintro rfl
        exact ⟨Or.inl rfl,ex⟩
    have hL : (lowHits G w).card = 1 := by rw [he,card_singleton]
    norm_num [hL,clmzSend,ey]
  · rw [full_low_payment G hc h7 ey (.inr hy)]
    have he : lowHits G w = {y} := by
      ext a
      rw [heL]
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,ha⟩
        rcases h with rfl | rfl
        · exact False.elim (ex ha)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl,ey⟩
    have hL : (lowHits G w).card = 1 := by rw [he,card_singleton]
    norm_num [hL,clmzSend,ex]
  · rcases mem_union.mp hw with h | h
    · exact False.elim (ex ((mem_fullNeighbours G x w).1 h).1.symm)
    · exact False.elim (ey ((mem_fullNeighbours G y w).1 h).1.symm)

/-- The two roots collect exactly one unit from each physical
full support; the internal tight transfer cancels. -/
theorem r44c_tight45_pool_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 4) (hy : G.degree y = 5)
    (e : G.Adj x y) :
    clmzCharge G x + clmzCharge G y = ((Tight45Pool G x y).card:ℚ) - 3 := by
  classical
  let U := Tight45Pool G x y
  have hdis : Disjoint U ({x,y}:Finset V) := by
    apply disjoint_left.mpr
    intro w hw hxy
    have h7 := (r44c_tight45_pool_low_subset G hc hx hy e hw).1
    simp only [mem_insert,mem_singleton] at hxy
    rcases hxy with rfl | rfl <;> omega
  let f := fun w => clmzNet G x w + clmzNet G y w
  have hU : ∑ w ∈ U, f w = (U.card:ℚ) := by
    rw [sum_congr rfl (fun w hw => r44c_tight45_pool_net G hc hS hx hy e hw)]
    simp [U]
  have hr : ∑ w ∈ ({x,y}:Finset V), f w = 0 := by
    rw [sum_pair e.ne]
    dsimp [f,clmzNet]
    ring
  have hzero (w : V) (_ : w ∈ (univ : Finset V)) (hw : w ∉ U ∪ {x,y}) : f w = 0 := by
    have hnx : w ≠ x := fun h => hw (mem_union_right _ (by simp [h]))
    have hny : w ≠ y := fun h => hw (mem_union_right _ (by simp [h]))
    have ex : ¬ G.Adj x w := by
      intro h
      exact hw (mem_union_left _ (mem_union_left _ ((mem_fullNeighbours G x w).2
        ⟨h,tight_other_neighbours_full G hc e (by omega) h hny⟩)))
    have ey : ¬ G.Adj y w := by
      intro h
      exact hw (mem_union_left _ (mem_union_right _ ((mem_fullNeighbours G y w).2
        ⟨h,tight_other_neighbours_full G hc e.symm (by omega) h hnx⟩)))
    have ex' : ¬ G.Adj w x := fun h => ex h.symm
    have ey' : ¬ G.Adj w y := fun h => ey h.symm
    simp [f,clmzNet,clmzSend,ex,ey,ex',ey']
  have hs : ∑ w, f w = (U.card:ℚ) := by
    rw [← sum_subset (subset_univ (U ∪ {x,y})) hzero,sum_union hdis,hU,hr,add_zero]
  rw [clmzCharge_eq_net,clmzCharge_eq_net,hx,hy]
  change (4:ℚ) - 6 + (∑ w, clmzNet G x w) + (5-6+∑ w, clmzNet G y w) =
    (U.card:ℚ)-3
  dsimp [f] at hs
  rw [sum_add_distrib] at hs
  linarith

end Main7A2
#print axioms Main7A2.r44c_tight45_pool_low_subset
#print axioms Main7A2.r44c_tight45_pool_net
#print axioms Main7A2.r44c_tight45_pool_charge
