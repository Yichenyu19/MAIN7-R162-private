import Main7A2.AuditR73FourCubicMixedClosed
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The entire full population splits into cubic and five private supports. -/
theorem r74_four_receiver_full_partition (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4) :
    degreeClass G 7 = privateCubicSupports G ∪ ActualFiveReceivers G := by
  classical
  have hb := r43c_ordinary_private_five_budget G hc hS
  have hz : (ActualClean G).card = 0 := by omega
  have hz0 := card_eq_zero.mp hz
  ext w
  constructor
  · intro hw
    have hw7 := (mem_degreeClass G w 7).1 hw
    have hpos : 0 < (lowHits G w).card := by
      by_contra hn
      have hm : w ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,hw7,by omega⟩
      rw [hz0] at hm
      simp at hm
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨e,hx5⟩ := (mem_lowHits G w x).1 hx
    have hmin := r68_ordinary_min_degree hc hS x
    have hn4 := r72_four_receivers_no_quartics hc hS hp x
    by_cases h3 : G.degree x = 3
    · apply mem_union_left
      apply mem_sdiff.mpr
      refine ⟨mem_filter.mpr ⟨hw,?_⟩,?_⟩
      · rw [r35c_neighboursIn_card]
        have h := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj w)).Nonempty from
          ⟨x,mem_filter.mpr ⟨(mem_degreeClass G x 3).2 h3,e⟩⟩)
        omega
      · rw [r67_C_empty_low_excess hc hS]
        simp
    · have hx5' : G.degree x = 5 := by omega
      have hF : w ∈ fullNeighbours G x := (mem_fullNeighbours G x w).2 ⟨e.symm,hw7⟩
      have he := (r72_four_receivers_five_profile hc hS hp hx5').2
      rw [← he] at hF
      exact mem_union_right _ (mem_filter.mp hF).1
  · intro hw
    rcases mem_union.mp hw with hw | hw
    · exact (mem_filter.mp (mem_sdiff.mp hw).1).1
    · exact (mem_degreeClass G w 7).2 (mem_filter.mp hw).2.1

theorem r74_saturated_five_no_six (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4)
    {w s : V} (hw : w ∈ ActualFiveReceivers G) (hs : G.degree s = 6) :
    ¬ G.Adj w s := by
  classical
  intro e
  let L := privateCubicSupports G
  obtain ⟨_,hw7,y,hy,hL⟩ := mem_filter.mp hw
  have hm : y ∈ lowHits G w := by rw [hL]; simp
  have ey := ((mem_lowHits G w y).1 hm).1
  have hsat := r72_four_cubic_five_receiver_saturation hc hS hg hw
  rw [r35c_neighboursIn_card] at hsat
  let A := L.filter (G.Adj w)
  let N := G.neighborFinset w
  have hsN : s ∈ N := (G.mem_neighborFinset w s).2 e
  have hyN : y ∈ N := (G.mem_neighborFinset w y).2 ey
  have hsy : s ≠ y := by intro h; rw [h] at hs; omega
  have hsub : A ⊆ (N.erase s).erase y := by
    intro u hu
    obtain ⟨huL,eu⟩ := mem_filter.mp hu
    have hu7 := (mem_degreeClass G u 7).1 (mem_filter.mp (mem_sdiff.mp huL).1).1
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,(G.mem_neighborFinset w u).2 eu⟩⟩
    · intro h; rw [h] at hu7; omega
    · intro h; rw [h] at hu7; omega
  have h := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mpr ⟨hsy.symm,hyN⟩),card_erase_of_mem hsN] at h
  have hN : N.card = 7 := by
    simpa [N] using hw7
  change (A.card:ℤ) = 6 at hsat
  omega

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.r74_four_receiver_full_partition
#print axioms Main7A2.AuditSpecial.r74_saturated_five_no_six
