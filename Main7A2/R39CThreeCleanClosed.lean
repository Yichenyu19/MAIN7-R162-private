import Main7A2.R39CSixFourGoodNeighbours
import Main7A2.R39CThreeCleanTwoSixGate
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A six-neighbour of a quartic with only two full neighbours
necessarily has a real clean neighbour. -/
theorem r39c_two_full_quartic_six_has_clean (hc : SevenCritical G)
    {v s : V} (hv : G.degree v = 4) (hs : G.degree s = 6) (e : G.Adj v s)
    (hf : (fullNeighbours G v).card = 2) :
    1 ≤ neighboursIn G (ActualClean G) s := by
  classical
  let A := (fullNeighbours G s).filter (fun w => lowHits G w ⊆ {v})
  have hA : 3 ≤ A.card := r39c_six_four_three_good hc (show SixFourRoot G v s from ⟨e,hv,hs⟩)
  obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < A.card by omega)
  obtain ⟨hwF,hL⟩ := mem_filter.mp hw
  obtain ⟨esw,hw7⟩ := (mem_fullNeighbours G s w).1 hwF
  have hzero : (lowHits G w).card = 0 := by
    apply card_eq_zero.mpr
    ext z
    simp only [notMem_empty,iff_false]
    intro hz
    have he : z = v := mem_singleton.mp (hL hz)
    subst z
    exact hwn ((mem_fullNeighbours G v w).2 ⟨((mem_lowHits G w v).1 hz).1.symm,hw7⟩)
  have hwZ : w ∈ ActualClean G := mem_filter.mpr ⟨mem_univ _,hw7,hzero⟩
  have hh := card_pos.mpr (show ((ActualClean G).filter (G.Adj s)).Nonempty from
    ⟨w,mem_filter.mpr ⟨hwZ,esw⟩⟩)
  rw [r35c_neighboursIn_card]
  omega

/-- The three-clean equality branch is impossible, without any
remaining external good-neighbour or saturated-support contract. -/
theorem r39c_three_clean_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 3) : False := by
  classical
  obtain ⟨v,hv,hf,hp⟩ := r39c_three_clean_requires_two_six G hc hS hC hz
  obtain ⟨hk,hp0,_⟩ := r38c_three_clean_parameters G hc hS hC hz
  have hn5 (w : V) (e : G.Adj v w) : G.degree w ≠ 5 := by
    intro hw
    have h := C5_equality_weighted_structure_closed hc (r34c_all_C5 hc hS)
      (r34c_parent_empty G hc hS) (r34c_B_empty_of_C G hc hS hC) hS hz hk hp0 hw
    exact h.1 v e.symm hv
  let N := G.neighborFinset v
  let F := fullNeighbours G v
  let D := N \ F
  have hN : N.card = 4 := by simpa [N] using hv
  have hFN : F ⊆ N := by
    intro w hw
    exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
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
    have hu5 := hn5 u e
    have hu7 : G.degree u ≠ 7 := fun h => huF ((mem_fullNeighbours G v u).2 ⟨e,h⟩)
    exact ⟨e,by omega⟩
  obtain ⟨evs,hs⟩ := data s (by rw [hDe]; simp)
  obtain ⟨evt,ht⟩ := data t (by rw [hDe]; simp)
  let W : Finset V := {s,t}
  let Z := ActualClean G
  let L := cubicSupports G
  have hsZ := r39c_two_full_quartic_six_has_clean G hc hv hs evs hf
  have htZ := r39c_two_full_quartic_six_has_clean G hc hv ht evt hf
  have hdis : Disjoint L W := by
    apply disjoint_left.mpr
    intro u hu hw
    have hu7 := (mem_degreeClass G u 7).1 (mem_filter.mp hu).1
    simp only [W,mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl <;> omega
  have hWslot : 2 ≤ edgesBetween G W Z := by
    unfold edgesBetween
    change 2 ≤ ∑ w ∈ ({s,t} : Finset V), neighboursIn G Z w
    rw [sum_pair hst]
    change 1 ≤ neighboursIn G Z s at hsZ
    change 1 ≤ neighboursIn G Z t at htZ
    omega
  have hLslot := (r37c_three_clean_slots G hc hS hC hz).1
  have hcap : edgesBetween G (L ∪ W) Z ≤ 21 := by
    rw [edgesBetween_comm G]
    unfold edgesBetween
    have hh := sum_le_sum (s := Z) (fun w hw => show neighboursIn G (L ∪ W) w ≤ (7:ℤ) from by
      have hw7 := (mem_filter.mp hw).2.1
      have hsub : (L ∪ W).filter (G.Adj w) ⊆ G.neighborFinset w := by
        intro u hu
        exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
      have h := card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
      rw [r35c_neighboursIn_card]
      omega)
    simp only [sum_const,nsmul_eq_mul] at hh
    change Z.card = 3 at hz
    rw [hz] at hh
    omega
  have hsum : edgesBetween G (L ∪ W) Z = edgesBetween G L Z + edgesBetween G W Z := by
    unfold edgesBetween
    exact sum_union hdis
  change 20 ≤ edgesBetween G L Z at hLslot
  omega

/-- Only the two-clean C5 signatures survive. -/
theorem r39c_C5_only_two_clean (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) : (ActualClean G).card = 2 := by
  have h := r36c_C5_terminal_closed G hc hS hC
  dsimp only at h
  rcases h with h | h
  · exact h.1
  · exact False.elim (r39c_three_clean_impossible G hc hS hC h.1)

end Main7A2
#print axioms Main7A2.r39c_two_full_quartic_six_has_clean
#print axioms Main7A2.r39c_three_clean_impossible
#print axioms Main7A2.r39c_C5_only_two_clean
