import Main7A2.Lean1R143IndependentQ0Rows
import Main7A2.AuditR99SigmaReceiverClosed
import Main7A2.AuditR97DoubleQuarticBound
import Main7A2.Lean1R143ThreeOwnerLabels

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
open ThreeOwnerArithmetic
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem private_mixed_disjoint (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    Disjoint (ActualFiveReceivers G) (MixedOwned G) := by
  classical
  apply disjoint_left.mpr
  intro w hp hm
  obtain ⟨_,_,v,_,he⟩ := mem_filter.mp hp
  have h := (r97_mixed_exact hc hS hm).1
  rw [he,card_singleton] at h
  omega

/-- Exact physical identification of the two kinds of single-owner support. -/
theorem single_owner_support_iff (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (w : V) : w ∈ ActualFiveReceivers G ∪ MixedOwned G ↔
      G.degree w = 7 ∧ ((FiveVertices G).filter (G.Adj w)).card = 1 := by
  classical
  constructor
  · intro hw
    rcases mem_union.mp hw with hp | hm
    · exact ⟨(mem_filter.mp hp).2.1,private_five_unique_owner hp⟩
    · have h := (r97_mixed_exact hc hS hm).2.1
      rw [r35c_neighboursIn_card] at h
      exact ⟨(mem_degreeClass G w 7).1 (mem_filter.mp hm).1,by omega⟩
  · rintro ⟨dw,hcard⟩
    have hf : neighboursIn G (FiveVertices G) w = 1 := by
      rw [r35c_neighboursIn_card,hcard]
      norm_num
    have hl : 0 ≤ neighboursIn G (Low G) w := by
      rw [r35c_neighboursIn_card]
      positivity
    by_cases hpos : 0 < neighboursIn G (Low G) w
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_degreeClass G w 7).2 dw,by omega,hpos⟩)
    · have he := lowHits_split (G:=G) w
      have hone : (lowHits G w).card = 1 := by omega
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((FiveVertices G).filter (G.Adj w)).card by omega)
      obtain ⟨hy5,ewy⟩ := mem_filter.mp hy
      exact mem_union_left _ ((five_receiver_iff_one_on_edge hc (mem_filter.mp hy5).2
        ((mem_fullNeighbours G y w).2 ⟨ewy.symm,dw⟩)).2 hone)

/-- The three abstract single-owner regions are exactly the physical
private and mixed vertices, rather than a selected subset. -/
theorem three_owner_single_regions (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y z : V} (hset : FiveVertices G = {x,y,z})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (w : V) :
    w ∈ ActualFiveReceivers G ∪ MixedOwned G ↔
      SingleRegion (fullNeighbours G x) (fullNeighbours G y) (fullNeighbours G z) w := by
  classical
  rw [single_owner_support_iff hc hS,hset]
  have hrow (v : V) : w ∈ fullNeighbours G v ↔ G.Adj w v ∧ G.degree w = 7 := by
    rw [mem_fullNeighbours,G.adj_comm]
  exact three_label_single_region hxy hxz hyz (G.Adj w) (G.degree w = 7)
    (fullNeighbours G x) (fullNeighbours G y) (fullNeighbours G z) w
    (hrow x) (hrow y) (hrow z)

theorem three_owner_no_triple (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y z : V} (hset : FiveVertices G = {x,y,z})
    (hA : (FiveVertices G).card = 3) (hm : (MidFiveSlots G x).card = 0)
    (w : V) (hx : w ∈ fullNeighbours G x) (hy : w ∈ fullNeighbours G y)
    (hz : w ∈ fullNeighbours G z) : False := by
  classical
  have hw := (mem_fullNeighbours G x w).1 hx
  have hsub : FiveVertices G ⊆ lowHits G w := by
    intro v hv
    have dv := (mem_filter.mp hv).2
    rw [hset] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with hv | hv | hv
    · subst v
      exact (mem_lowHits G w x).2 ⟨hw.1.symm,by omega⟩
    · subst v
      exact (mem_lowHits G w y).2 ⟨((mem_fullNeighbours G y w).1 hy).1.symm,by omega⟩
    · subst v
      exact (mem_lowHits G w z).2 ⟨((mem_fullNeighbours G z w).1 hz).1.symm,by omega⟩
  have hcard := card_le_card hsub
  have hh := card_le_card (three_owner_large_low_subset hc hS hw.2 (by omega))
  have h3 : (lowHits G w).card = 3 := by omega
  have hC := r67_C_empty_low_excess hc hS
  have hmem : w ∈ MidFiveSlots G x := mem_filter.mpr ⟨hx,h3,by simp [hC]⟩
  have hpos := card_pos.mpr ⟨w,hmem⟩
  omega

theorem three_owner_mixed_row_le_one (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x : V} (dx : G.degree x = 5)
    (hiso : ∀ v, G.Adj x v → G.degree v ≠ 5)
    (hf : (fullNeighbours G x).card = 3) :
    (fullNeighbours G x ∩ MixedOwned G).card ≤ 1 := by
  classical
  have hsub : fullNeighbours G x ∩ MixedOwned G ⊆
      (fullNeighbours G x).filter (fun w => FiveCredit G w = 1/2) := by
    intro w hw
    obtain ⟨hF,hM⟩ := mem_inter.mp hw
    have h := r97_mixed_exact hc hS hM
    apply mem_filter.mpr
    refine ⟨hF,?_⟩
    unfold FiveCredit
    rw [h.1,h.2.1]
    norm_num
  exact (card_le_card hsub).trans (coverage_three_full_mixed_le_one hc hS dx hiso hf)

theorem three_owner_mark_union {x y z : V} (hset : FiveVertices G = {x,y,z}) :
    MarkedSix G = ThreeOwnerSixRow G x ∪ ThreeOwnerSixRow G y ∪ ThreeOwnerSixRow G z := by
  classical
  ext s
  simp only [MarkedSix,ThreeOwnerSixRow,mem_filter,mem_degreeClass,mem_union,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨ds,v,dv,esv⟩
    have hv : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
    rw [hset] at hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact .inl (.inl ⟨esv.symm,ds⟩)
    · exact .inl (.inr ⟨esv.symm,ds⟩)
    · exact .inr ⟨esv.symm,ds⟩
  · intro hs
    have hx : x ∈ FiveVertices G := by rw [hset]; simp
    have hy : y ∈ FiveVertices G := by rw [hset]; simp
    have hz : z ∈ FiveVertices G := by rw [hset]; simp
    rcases hs with (h | h) | h
    · exact ⟨h.2,x,(mem_filter.mp hx).2,h.1.symm⟩
    · exact ⟨h.2,y,(mem_filter.mp hy).2,h.1.symm⟩
    · exact ⟨h.2,z,(mem_filter.mp hz).2,h.1.symm⟩

theorem three_owner_six_incidence {x y z : V}
    (hset : FiveVertices G = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    edgesBetween G (FiveVertices G) (degreeClass G 6) =
      ((ThreeOwnerSixRow G x).card:ℤ) + (ThreeOwnerSixRow G y).card +
        (ThreeOwnerSixRow G z).card := by
  classical
  have hr (v : V) : neighboursIn G (degreeClass G 6) v =
      ((ThreeOwnerSixRow G v).card:ℤ) := by
    rw [r35c_neighboursIn_card]
    have he : (degreeClass G 6).filter (G.Adj v) = ThreeOwnerSixRow G v := by
      ext s
      simp only [ThreeOwnerSixRow,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
      tauto
    rw [he]
  unfold edgesBetween
  rw [sum_congr rfl (fun v _ => hr v),hset]
  simp [hxy,hxz,hyz]
  ring

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.three_owner_six_incidence
#print axioms Main7A2.Lean1R143.three_owner_single_regions
