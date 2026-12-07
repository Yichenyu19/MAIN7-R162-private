import Main7A2.R40CLocalDoubleReceiver
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Actual private quartic supports, not a formal receiver quota. -/
def PrivateQuarticSupports : Finset V :=
  univ.filter (fun w => G.degree w = 7 ∧ ∃ z, G.degree z = 4 ∧ lowHits G w = {z})

/-- A private cubic support that has only one real receiver. -/
def DeficientCubicSupports : Finset V :=
  (privateCubicSupports G).filter (fun y =>
    neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y < 2)

theorem r40c_deficient_has_quartic_support (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y : V} (hy : y ∈ DeficientCubicSupports G) :
    ∃ w ∈ PrivateQuarticSupports G, G.Adj y w := by
  classical
  obtain ⟨hyL,hyR⟩ := mem_filter.mp hy
  obtain ⟨hy7,hypos⟩ := mem_filter.mp (mem_sdiff.mp hyL).1
  rw [r35c_neighboursIn_card] at hypos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
  obtain ⟨hx3,eyx⟩ := mem_filter.mp hx
  have hS' := hS
  rw [defectSum_eq] at hS'
  unfold edgeCount vertexCount at hS'
  have hn2 := r34c_no_two G hc hS'
  by_contra hn
  have hnone (w z : V) (e : G.Adj y w) (hw : G.degree w = 7)
      (hz : G.degree z = 4) : lowHits G w ≠ {z} := by
    intro h
    exact hn ⟨w,mem_filter.mpr ⟨mem_univ _,hw,z,hz,h⟩,e⟩
  have h := AuditReceiver.General.r40c_two_receivers_of_no_adjacent_private_four hc eyx.symm
    ((mem_degreeClass G x 3).1 hx3) ((mem_degreeClass G y 7).1 hy7) hn2 hnone
  omega

/-- The missing second-receiver incidences are counted at actual
private cubic supports, rather than discarding their multiplicity. -/
theorem r40c_two_clean_deficit_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    ((clmzC G).card : ℤ) + 6*((degreeClass G 3).card : ℤ) ≤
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
  have hZ : edgesBetween G Z U ≤ 7*(Z.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7:ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : U.filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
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
  change (C.card : ℤ) + 6*((degreeClass G 3).card : ℤ) ≤ 14 + 6*(P.card : ℤ) + D.card
  omega

/-- Every deficient cubic support demands one physical slot of a
private quartic support; each such support has at most six slots. -/
theorem r40c_deficit_quartic_capacity (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (DeficientCubicSupports G).card ≤ 6*(PrivateQuarticSupports G).card := by
  classical
  let D := DeficientCubicSupports G
  let Q := PrivateQuarticSupports G
  have hD7 (y : V) (hy : y ∈ D) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).1
  have hD : (D.card : ℤ) ≤ edgesBetween G D Q := by
    unfold edgesBetween
    have hh := sum_le_sum (s := D) (fun y hy => show (1:ℤ) ≤ neighboursIn G Q y from by
      obtain ⟨w,hw,eyw⟩ := r40c_deficient_has_quartic_support G hc hS hy
      have hm : w ∈ Q.filter (G.Adj y) := mem_filter.mpr ⟨hw,eyw⟩
      have hp := card_pos.mpr (show (Q.filter (G.Adj y)).Nonempty from ⟨w,hm⟩)
      rw [r35c_neighboursIn_card]
      omega)
    simpa using hh
  have hQ : edgesBetween G Q D ≤ 6*(Q.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Q, (6:ℤ) := by
        apply sum_le_sum
        intro w hw
        obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hw
        have hzL : z ∈ lowHits G w := by rw [hL]; simp
        have ez := ((mem_lowHits G w z).1 hzL).1
        have hsub : D.filter (G.Adj w) ⊆ (G.neighborFinset w).erase z := by
          intro u hu
          obtain ⟨huD,eu⟩ := mem_filter.mp hu
          refine mem_erase.mpr ⟨?_,(G.mem_neighborFinset w u).2 eu⟩
          intro h
          subst u
          have h7 := hD7 z huD
          omega
        have h := card_le_card hsub
        rw [card_erase_of_mem ((G.mem_neighborFinset w z).2 ez),SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  have h := edgesBetween_comm G D Q
  change D.card ≤ 6*Q.card
  omega

/-- R63 excludes the old (2,1) signature; in every surviving
two-clean branch an actual private quartic support is forced. -/
theorem r40c_two_clean_remaining (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    let k := (clmzC G).card
    let p := (ActualFiveReceivers G).card
    let g := (degreeClass G 3).card
    let d := (DeficientCubicSupports G).card
    (p = 1 ∧ k = 3 ∧ 3 ≤ g ∧ g ≤ 4 ∧ 1 ≤ d) ∨
    (p = 1 ∧ k = 4 ∧ g = 4 ∧ 8 ≤ d) ∨
    (p = 2 ∧ k = 4 ∧ 4 ≤ g ∧ g ≤ 6 ∧ 2 ≤ d) ∨
    (p = 2 ∧ k = 5 ∧ g = 5 ∧ 9 ≤ d) ∨
    (p = 3 ∧ k = 6 ∧ g = 6 ∧ 10 ≤ d) := by
  dsimp only
  have h := r37c_two_clean_signatures G hc hS hC hz
  dsimp only at h
  have hb := r40c_two_clean_deficit_budget G hc hS hC hz
  rcases h with h | h | h | h | h | h
  · exact False.elim (r63_two_clean_single_P_equal_impossible hc hS hz h.1 (by omega))
  all_goals omega

theorem r40c_two_clean_requires_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 2) :
    (PrivateQuarticSupports G).Nonempty := by
  have h := r40c_two_clean_remaining G hc hS hC hz
  dsimp only at h
  have hcap := r40c_deficit_quartic_capacity G hc hS
  apply card_pos.mp
  rcases h with h | h | h | h | h <;> omega

end Main7A2
#print axioms Main7A2.r40c_deficient_has_quartic_support
#print axioms Main7A2.r40c_two_clean_deficit_budget
#print axioms Main7A2.r40c_deficit_quartic_capacity
#print axioms Main7A2.r40c_two_clean_remaining
#print axioms Main7A2.r40c_two_clean_requires_private_four
