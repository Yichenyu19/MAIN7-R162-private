import Main7A2.R40CQuarticSmallCharge
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Charge-free six-side clean incidences still occupy physical
slots and must be included in the deficit inequality. -/
theorem r40c_two_clean_deficit_reserved (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) (W : Finset V)
    (hW : ∀ w ∈ W, G.degree w = 6) :
    ((clmzC G).card : ℤ) + 6*((degreeClass G 3).card : ℤ) +
      edgesBetween G W (ActualClean G) ≤
      14 + 6*((ActualFiveReceivers G).card : ℤ) + (DeficientCubicSupports G).card := by
  classical
  let C := clmzC G
  let L := privateCubicSupports G
  let Z := ActualClean G
  let P := ActualFiveReceivers G
  let R := Z ∪ P
  let U := C ∪ L
  let D := DeficientCubicSupports G
  have hCL : Disjoint C L := by
    apply disjoint_left.mpr
    intro v hv hL
    exact (mem_sdiff.mp hL).2 hv
  have hU (u : V) (hu : u ∈ U) : G.degree u = 7 := by
    rcases mem_union.mp hu with h | h
    · exact ((mem_clmzC G u).1 h).1
    · exact (mem_degreeClass G u 7).1 (mem_filter.mp (mem_sdiff.mp h).1).1
  have hCslot : 3 * (C.card : ℤ) ≤ edgesBetween G C R := by
    unfold edgesBetween
    have h := sum_le_sum (s := C) (fun y hy => C5_actual_receivers_ge_three hc (r34c_all_C5 hc hS) hy)
    simpa [R,Z,P,mul_comm] using h
  have hLslot : 2*(L.card : ℤ) - D.card ≤ edgesBetween G L R := by
    unfold edgesBetween
    have hh := sum_le_sum (s := L) (fun y hy => show
      (2:ℤ) - (if y ∈ D then 1 else 0) ≤ neighboursIn G R y from by
        have h := r35c_private_cubic_receiver G hc hy
        by_cases hd : y ∈ D
        · simpa [hd,R,Z,P] using h
        · have htwo : 2 ≤ neighboursIn G R y := by
            by_contra hn
            exact hd (mem_filter.mpr ⟨hy,by simpa [R,Z,P] using (show neighboursIn G R y < 2 by omega)⟩)
          simpa [hd] using htwo)
    have hDsub : D ⊆ L := filter_subset _ _
    have hDfilter : L.filter (fun y => y ∈ D) = D := by
      ext y
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨hDsub h,h⟩⟩
    rw [sum_sub_distrib,← sum_filter,hDfilter] at hh
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    omega
  have hleft : edgesBetween G U R = edgesBetween G C R + edgesBetween G L R := by
    unfold edgesBetween U
    exact sum_union hCL
  have hUW : Disjoint U W := by
    apply disjoint_left.mpr
    intro w hw h'
    have h7 := hU w hw
    have h6 := hW w h'
    omega
  have hZW : edgesBetween G Z (U ∪ W) ≤ 7*(Z.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7:ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : (U ∪ W).filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  have hZWsum : edgesBetween G (U ∪ W) Z = edgesBetween G U Z + edgesBetween G W Z := by
    unfold edgesBetween
    exact sum_union hUW
  have heZU := edgesBetween_comm G Z U
  have heZUW := edgesBetween_comm G Z (U ∪ W)
  have hP : edgesBetween G P U ≤ 6*(P.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ P, (6:ℤ) := sum_le_sum (fun w hw => private_five_full_slots (fun u hu => hU u hu) hw)
      _ = _ := by simp [mul_comm]
  have hright : edgesBetween G R U = edgesBetween G Z U + edgesBetween G P U := by
    unfold edgesBetween R
    exact sum_union actual_receiver_disjoint
  have he := edgesBetween_comm G U R
  have hcard := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  change L.card + C.card = 3*(degreeClass G 3).card at hcard
  change Z.card = 2 at hz
  change (C.card : ℤ) + 6*((degreeClass G 3).card : ℤ) + edgesBetween G W Z ≤ 14 + 6*(P.card : ℤ) + D.card
  omega


theorem r40c_gap_one_extra_clean_slots (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1) :
    ∃ W : Finset V, (∀ w ∈ W, G.degree w = 6) ∧
      2 ≤ edgesBetween G W (ActualClean G) := by
  classical
  obtain ⟨w,hw⟩ := r40c_two_clean_requires_private_four G hc hS hC hz
  obtain ⟨_,hw7,v,hv,hL⟩ := mem_filter.mp hw
  have hm : v ∈ lowHits G w := by rw [hL]; simp
  have evw := ((mem_lowHits G w v).1 hm).1.symm
  have hp : (PrivateFourSlots G v).Nonempty := ⟨w,mem_filter.mpr
    ⟨(mem_fullNeighbours G v w).2 ⟨evw,hw7⟩,by rw [hL,card_singleton]⟩⟩
  obtain ⟨hf,_⟩ := r40c_private_four_gap_one_two_full G hc hS hC hz hgap hv hp
  let N := G.neighborFinset v
  let F := fullNeighbours G v
  let D := N \ F
  have hN : N.card = 4 := by
    change (G.neighborFinset v).card = 4
    rw [SimpleGraph.card_neighborFinset_eq_degree,hv]
  have hFN : F ⊆ N := by
    intro u hu
    exact (G.mem_neighborFinset v u).2 ((mem_fullNeighbours G v u).1 hu).1
  have hD : D.card = 2 := by
    dsimp [D]
    rw [card_sdiff_of_subset hFN,hN]
    change F.card = 2 at hf
    omega
  obtain ⟨s,t,hst,hDe⟩ := card_eq_two.mp hD
  have data (u : V) (hu : u ∈ D) : G.Adj v u ∧ G.degree u = 6 := by
    obtain ⟨huN,huF⟩ := mem_sdiff.mp hu
    have e := (G.mem_neighborFinset v u).1 huN
    have hsum := critical_adj_degree_sum G hc e
    have hmax := hc.max_degree_le u
    have hu5 : G.degree u ≠ 5 := by
      intro h
      have hh := r62_two_clean_tight45_requires_gap hc hS hz hv h e
      omega
    have hu7 : G.degree u ≠ 7 := fun h => huF ((mem_fullNeighbours G v u).2 ⟨e,h⟩)
    exact ⟨e,by omega⟩
  obtain ⟨evs,hs⟩ := data s (by rw [hDe]; simp)
  obtain ⟨evt,ht⟩ := data t (by rw [hDe]; simp)
  have hsZ := r39c_two_full_quartic_six_has_clean G hc hv hs evs hf
  have htZ := r39c_two_full_quartic_six_has_clean G hc hv ht evt hf
  refine ⟨{s,t},?_,?_⟩
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  · unfold edgesBetween
    rw [sum_pair hst]
    omega

/-- The two forced six incidences already rule out the five-centre
branch and the maximal cubic count at four centres. -/
theorem r40c_gap_one_stronger_cubic_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2)
    (hgap : (clmzC G).card ≤ 2*(ActualFiveReceivers G).card + 1) :
    2*(clmzC G).card + 3*(degreeClass G 3).card + 2 ≤
      14 + 6*(ActualFiveReceivers G).card := by
  obtain ⟨W,hW,hslot⟩ := r40c_gap_one_extra_clean_slots G hc hS hC hz hgap
  have hb := r40c_two_clean_deficit_reserved G hc hS hC hz W hW
  have hd : (DeficientCubicSupports G).card ≤ (privateCubicSupports G).card :=
    card_le_card (filter_subset _ _)
  have hl := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  omega

theorem r40c_two_clean_pruned_signatures (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    let k := (clmzC G).card
    let p := (ActualFiveReceivers G).card
    let g := (degreeClass G 3).card
    (p = 1 ∧ k = 3 ∧ 3 ≤ g ∧ g ≤ 4) ∨
    (p = 1 ∧ k = 4 ∧ g = 4) ∨
    (p = 2 ∧ k = 4 ∧ 4 ≤ g ∧ g ≤ 5) ∨
    (p = 3 ∧ k = 6 ∧ g = 6) := by
  dsimp only
  have h := r40c_two_clean_remaining G hc hS hC hz
  dsimp only at h
  rcases h with h | h | h | h | h
  · omega
  · omega
  · have h' := r40c_gap_one_stronger_cubic_bound G hc hS hC hz (by omega)
    omega
  · have h' := r40c_gap_one_stronger_cubic_bound G hc hS hC hz (by omega)
    omega
  · omega

end Main7A2
#print axioms Main7A2.r40c_two_clean_deficit_reserved
#print axioms Main7A2.r40c_gap_one_extra_clean_slots
#print axioms Main7A2.r40c_gap_one_stronger_cubic_bound
#print axioms Main7A2.r40c_two_clean_pruned_signatures
