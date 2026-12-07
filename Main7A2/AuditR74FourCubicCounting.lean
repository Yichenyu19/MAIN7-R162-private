import Main7A2.AuditR74FourCubicIncidences
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def MarkedSix (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 6).filter (fun s => ∃ y, G.degree y = 5 ∧ G.Adj s y)

theorem r74_cubic_support_six_capacity (hc : SevenCritical G)
    {w : V} (hw : w ∈ privateCubicSupports G) :
    neighboursIn G (degreeClass G 6) w ≤ 1 := by
  classical
  obtain ⟨hw7,hpos⟩ := mem_filter.mp (mem_sdiff.mp hw).1
  have hw7' := (mem_degreeClass G w 7).1 hw7
  rw [r35c_neighboursIn_card] at hpos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
  obtain ⟨hx3,e⟩ := mem_filter.mp hx
  have hx3' := (mem_degreeClass G x 3).1 hx3
  let A := (G.neighborFinset w).filter (fun u => G.degree u = 7 ∧ u ≠ x)
  let B := (degreeClass G 6).filter (G.Adj w)
  have hval := hc.vizing_adjacency e
  change 8 ≤ G.degree x + A.card at hval
  have hsub : A ∪ B ⊆ (G.neighborFinset w).erase x := by
    intro u hu
    rcases mem_union.mp hu with h | h
    · obtain ⟨huN,_,hne⟩ := mem_filter.mp h
      exact mem_erase.mpr ⟨hne,huN⟩
    · obtain ⟨hu6,eu⟩ := mem_filter.mp h
      have hu6' := (mem_degreeClass G u 6).1 hu6
      exact mem_erase.mpr ⟨fun he => by rw [he] at hu6'; omega,(G.mem_neighborFinset w u).2 eu⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro u hu hv
    have h7 := (mem_filter.mp hu).2.1
    have h6 := (mem_degreeClass G u 6).1 (mem_filter.mp hv).1
    omega
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,card_erase_of_mem ((G.mem_neighborFinset w x).2 e),
    SimpleGraph.card_neighborFinset_eq_degree,hw7'] at h
  rw [r35c_neighboursIn_card]
  change (B.card:ℤ) ≤ 1
  omega

theorem r74_four_cubic_six_upper (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4) :
    edgesBetween G (degreeClass G 6) (degreeClass G 7) ≤ 12 := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  let W := degreeClass G 6
  have hp := r73_four_cubic_only_four_receivers hc hS hg
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hg] at hL
  change L.card + 0 = 3*4 at hL
  have hd : Disjoint L P := by
    apply disjoint_left.mpr
    intro w hw hwP
    have hh := (mem_filter.mp (mem_sdiff.mp hw).1).2
    rw [r35c_neighboursIn_card] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
    obtain ⟨hx3,e⟩ := mem_filter.mp hx
    obtain ⟨_,_,y,hy,hL'⟩ := mem_filter.mp hwP
    have h3 := (mem_degreeClass G x 3).1 hx3
    have hm := (mem_lowHits G w x).2 ⟨e,by omega⟩
    rw [hL',mem_singleton] at hm
    rw [hm] at h3
    omega
  have hleft : edgesBetween G L W ≤ (L.card:ℤ) := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun w hw => r74_cubic_support_six_capacity hc hw)
    simpa using h
  have hright : edgesBetween G P W = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro w hw
    rw [r35c_neighboursIn_card]
    have hE : W.filter (G.Adj w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨hs6,e⟩ := mem_filter.mp hs
      exact r74_saturated_five_no_six hc hS hg hw ((mem_degreeClass G s 6).1 hs6) e
    rw [hE,card_empty]
    norm_num
  rw [edgesBetween_comm G, r74_four_receiver_full_partition hc hS hp]
  change edgesBetween G (L ∪ P) W ≤ 12
  unfold edgesBetween
  rw [sum_union hd]
  change edgesBetween G L W + edgesBetween G P W ≤ 12
  omega

theorem r74_marked_six_lower (hc : SevenCritical G) :
    3*((MarkedSix G).card:ℤ) ≤ edgesBetween G (MarkedSix G) (degreeClass G 7) := by
  classical
  unfold edgesBetween
  have h := sum_le_sum (s := MarkedSix G) (fun s hs => show
    (3:ℤ) ≤ neighboursIn G (degreeClass G 7) s from by
      obtain ⟨_,y,hy,e⟩ := mem_filter.mp hs
      have hh := full_count_val G hc e
      rw [hy] at hh
      omega)
  simpa [mul_comm] using h

theorem r74_four_cubic_marked_le_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4) :
    (MarkedSix G).card ≤ 4 := by
  classical
  have h1 := r74_marked_six_lower (G := G) hc
  have h2 := r74_four_cubic_six_upper hc hS hg
  have h3 : edgesBetween G (MarkedSix G) (degreeClass G 7) ≤
      edgesBetween G (degreeClass G 6) (degreeClass G 7) := by
    unfold edgesBetween
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro s _ _
    rw [r35c_neighboursIn_card]
    positivity
  omega

/-- A sharply delimited interface, without importing any shared-six
assertion as an axiom. -/
theorem r74_cubic_le_three_of_marked_lower (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hmark : (ActualFiveReceivers G).card = 4 → 5 ≤ (MarkedSix G).card) :
    (degreeClass G 3).card ≤ 3 := by
  have h := r71_ordinary_cubic_le_four hc hS
  by_contra hn
  have hg : (degreeClass G 3).card = 4 := by omega
  have hp := r73_four_cubic_only_four_receivers hc hS hg
  have h1 := hmark hp
  have h2 := r74_four_cubic_marked_le_four hc hS hg
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r74_cubic_support_six_capacity
#print axioms Main7A2.AuditSpecial.r74_four_cubic_six_upper
#print axioms Main7A2.AuditSpecial.r74_marked_six_lower
#print axioms Main7A2.AuditSpecial.r74_four_cubic_marked_le_four
#print axioms Main7A2.AuditSpecial.r74_cubic_le_three_of_marked_lower
