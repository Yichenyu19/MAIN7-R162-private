import Main7A2.AuditR67TriangleSixContradiction
import Main7A2.AuditR65SinglePClosed
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Instantiate the actual two triangles, not an auxiliary model. -/
theorem r67_common_six_retained_C_impossible (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∈ commonPresent φ) : False := by
  classical
  obtain ⟨z,a,hz,ha,ezw,_⟩ := h5 w hwC
  have hw := ((mem_clmzC G w).1 hwC).1
  have hxw : x ≠ w := by intro h; rw [h,hw] at hx; omega
  have eyw := (fanRoot_adj_iff.mp f).1
  let N := (G.neighborFinset z).erase w
  have hN : N.card = 2 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset z w).2 ezw),SimpleGraph.card_neighborFinset_eq_degree,hz]
  obtain ⟨u,v,huv,hNv⟩ := card_eq_two.mp hN
  have data (a : V) (ha : a ∈ N) :
      G.Adj w a ∧ G.degree a = 7 ∧ G.Adj a z := by
    obtain ⟨haw,haz⟩ := mem_erase.mp ha
    have eza := (G.mem_neighborFinset z a).1 haz
    obtain ⟨ewa,ha7,_⟩ := C5_two_clean_private_stars hc ezw hz hwC hy eyw.symm hz2 a eza haw
    exact ⟨ewa,ha7,eza.symm⟩
  obtain ⟨ewu,hu,euz⟩ := data u (by rw [hNv]; simp)
  obtain ⟨ewv,hv,evz⟩ := data v (by rw [hNv]; simp)
  have hxu : x ≠ u := by intro h; rw [h,hu] at hx; omega
  have hxv : x ≠ v := by intro h; rw [h,hv] at hx; omega
  have hyu : y ≠ u := by intro h; rw [h,hu] at hy; omega
  have hyv : y ≠ v := by intro h; rw [h,hv] at hy; omega
  let T : CTriangleSix G x y w z s u v :=
    ⟨e,hx,hy,hwC,hz,hs,hu,hv,hsx,huv,f,l,
      fanRoot_adj_of_ne ezw.symm hxw.symm f.ne.symm,
      fanRoot_adj_of_ne ewu hxw.symm f.ne.symm,
      fanRoot_adj_of_ne euz hxu.symm hyu.symm,
      fanRoot_adj_of_ne ewv hxw.symm f.ne.symm,
      fanRoot_adj_of_ne evz hxv.symm hyv.symm⟩
  exact T.impossible hc hz2 φ hf hl

/-- No five-owner can have two C neighbours and two six neighbours
in the genuine two-clean C5 configuration. -/
theorem r67_two_C_two_six_impossible (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y s w u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hwC : w ∈ clmzC G) (huC : u ∈ clmzC G) (hwu : w ≠ u)
    (eys : G.Adj y s) (eyw : G.Adj y w) (eyu : G.Adj y u) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hw := ((mem_clmzC G w).1 hwC).1
  have hu := ((mem_clmzC G u).1 huC).1
  have hwx : w ≠ x := by intro h; rw [h,hx] at hw; omega
  have hux : u ≠ x := by intro h; rw [h,hx] at hu; omega
  have hsw : s ≠ w := by intro h; rw [h,hw] at hs; omega
  have hsu : s ≠ u := by intro h; rw [h,hu] at hs; omega
  let l : (FanRoot G x y).Adj y s := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  let f : (FanRoot G x y).Adj y w := (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
  let j : (FanRoot G x y).Adj y u := (fanRoot_adj_of_ne eyu.symm hux eyu.ne.symm).symm
  have hl := r66_two_C_second_six_common hc h5 hz2 e hx hy hs hsx hwC huC hwu φ l f j
  have hf : φ.colour f ∈ commonPresent φ := by
    by_contra h
    exact r67_common_six_retained_C_impossible hc h5 hz2 e hx hy hwC hs hsx φ f l h hl
  have hj : φ.colour j ∈ commonPresent φ := by
    by_contra h
    exact r67_common_six_retained_C_impossible hc h5 hz2 e hx hy huC hs hsx φ j l h hl
  have hsub : ({φ.colour l,φ.colour f,φ.colour j} : Finset (Fin 7)) ⊆ commonPresent φ := by
    intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> assumption
  have h := card_le_card hsub
  have hcard := commonPresent_card hc e φ
  rw [hx,hy] at hcard
  have h3 : ({φ.colour l,φ.colour f,φ.colour j} : Finset (Fin 7)).card = 3 := by
    rw [card_insert_of_notMem (by simp [φ.proper l f hsw,φ.proper l j hsu]),
      card_pair (φ.proper f j hwu)]
  omega

/-- The entire C region is excluded at defect at most two. -/
theorem r67_C_empty_low_excess (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    clmzC G = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hC : (clmzC G).Nonempty := ⟨w,hw⟩
  obtain ⟨hz,hk,_,hp⟩ := r65_C5_only_double_P hc hS hC
  have he : (clmzC G).card = 2*(ActualFiveReceivers G).card := by omega
  have h5 := all_C5_low_excess hc hS
  obtain ⟨z,y,_,hy,_,ewy⟩ := h5 w hw
  have hwN : w ∈ CNeighbours G y := mem_filter.mpr ⟨hw,ewy.symm⟩
  have hpos := card_pos.mpr (show (CNeighbours G y).Nonempty from ⟨w,hwN⟩)
  have hbound := r66_double_P_no_four_C_owner hc hS hz he hy
  have hsig := r65_two_clean_zero_signatures hc hS hz he hy
  dsimp only at hsig
  have hf : (fullNeighbours G y).card = 3 := by omega
  have hcc : (CNeighbours G y).card = 2 := by omega
  obtain ⟨u,hu,hnw⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w} : Finset V).card < (CNeighbours G y).card by simp [hcc])
  have huw : u ≠ w := by simpa using hnw
  obtain ⟨huC,eyu⟩ := mem_filter.mp hu
  let S := G.neighborFinset y \ fullNeighbours G y
  have hsub : fullNeighbours G y ⊆ G.neighborFinset y := by
    intro a ha
    exact (G.mem_neighborFinset y a).2 ((mem_fullNeighbours G y a).1 ha).1
  have hS2 : S.card = 2 := by
    dsimp [S]
    rw [card_sdiff_of_subset hsub,SimpleGraph.card_neighborFinset_eq_degree,hy,hf]
  obtain ⟨x,s,hxs,hpair⟩ := card_eq_two.mp hS2
  obtain ⟨hn4,hn5⟩ := r64_two_clean_no_low_edges_small_gap hc hS hz (by omega) hy
  have data (a : V) (ha : a ∈ S) : G.Adj y a ∧ G.degree a = 6 := by
    obtain ⟨haN,haF⟩ := mem_sdiff.mp ha
    have eya := (G.mem_neighborFinset y a).1 haN
    have ha7 : G.degree a ≠ 7 := fun h => haF ((mem_fullNeighbours G y a).2 ⟨eya,h⟩)
    have ha4 := hn4 a eya
    have ha5 := hn5 a eya
    have hsum := critical_adj_degree_sum G hc eya
    have hmax := hc.max_degree_le a
    exact ⟨eya,by omega⟩
  obtain ⟨eyx,hx⟩ := data x (by rw [hpair]; simp)
  obtain ⟨eys,hs⟩ := data s (by rw [hpair]; simp)
  exact r67_two_C_two_six_impossible hc h5 hz eyx.symm hx hy hs hxs.symm
    hw huC huw.symm eys ewy.symm eyu

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r67_common_six_retained_C_impossible
#print axioms Main7A2.AuditSpecial.r67_two_C_two_six_impossible
#print axioms Main7A2.AuditSpecial.r67_C_empty_low_excess
