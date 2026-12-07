import Main7A2.AuditR94QuarticSaturation
import Main7A2.R49CCommonNeighbourBound
open Main7 Finset Main7A2.AuditParity Main7A2.AuditSpecial.MarkedBudget
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact inclusion-exclusion capacity, retaining the overlap loss. -/
theorem collab_quartic_union_capacity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y t : V} (dx : G.degree x = 4) (dy : G.degree y = 4)
    (ht : t ∈ fullNeighbours G x ∩ fullNeighbours G y)
    (hl : (lowHits G t).card = 2) :
    let A := fullNeighbours G t
    let X := fullNeighbours G x
    let Y := fullNeighbours G y
    let Q := degreeClass G 7
    13 + ((A ∩ X ∩ Y).card : ℤ) ≤
      (Q.card : ℤ) + ((X ∩ Y).card : ℤ) +
      neighboursIn G (degreeClass G 6) t +
      ((A ∩ X).card : ℤ) + ((A ∩ Y).card : ℤ) := by
  classical
  dsimp only
  let A := fullNeighbours G t
  let X := fullNeighbours G x
  let Y := fullNeighbours G y
  let Q := degreeClass G 7
  have dt := ((mem_fullNeighbours G x t).1 (mem_inter.mp ht).1).2
  have hX : X.card = 4 := r94_quartic_full_card hc hS dx
  have hY : Y.card = 4 := r94_quartic_full_card hc hS dy
  have hQ (v : V) : fullNeighbours G v ⊆ Q := by
    intro w hw
    exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G v w).1 hw).2
  have hsub : X ∪ Y ⊆ Q := union_subset (hQ x) (hQ y)
  have hU := card_union_add_card_inter X Y
  have hOut : (Q \ (X ∪ Y)).card + (X ∪ Y).card = Q.card :=
    by rw [card_sdiff_of_subset hsub]; have h := card_le_card hsub; omega
  have hcover : A ⊆ (A ∩ X) ∪ (A ∩ Y) ∪ (Q \ (X ∪ Y)) := by
    intro v hv
    by_cases hx : v ∈ X
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv,hx⟩))
    by_cases hy : v ∈ Y
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv,hy⟩))
    exact mem_union_right _ (mem_sdiff.mpr ⟨hQ t hv,by simp [hx,hy]⟩)
  have hI : (A ∩ X) ∩ (A ∩ Y) = A ∩ X ∩ Y := by
    ext v
    simp only [mem_inter]
    tauto
  have h1 := card_le_card hcover
  have h2 := card_union_le ((A ∩ X) ∪ (A ∩ Y)) (Q \ (X ∪ Y))
  have h3 := card_union_add_card_inter (A ∩ X) (A ∩ Y)
  rw [hI] at h3
  have h4 := four_class_degree hc t
  have h5 := lowHits_split (G := G) t
  rw [dt] at h4
  rw [hl] at h5
  have he : (degreeClass G 7).filter (G.Adj t) = A := by
    ext v
    simp [A,mem_fullNeighbours,mem_degreeClass,and_comm]
  rw [r35c_neighboursIn_card (G := G) (degreeClass G 7) t,he] at h4
  change 13 + ((A ∩ X ∩ Y).card : ℤ) ≤ (Q.card : ℤ) +
    ((X ∩ Y).card : ℤ) + neighboursIn G (degreeClass G 6) t +
    ((A ∩ X).card : ℤ) + ((A ∩ Y).card : ℤ)
  omega

/-- Unconditional weaker bound using the already verified R49
two-common-neighbour theorem. -/
theorem collab_quartic_union_weak (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y t : V} (dx : G.degree x = 4) (dy : G.degree y = 4)
    (hxy : x ≠ y) (ht : t ∈ fullNeighbours G x ∩ fullNeighbours G y)
    (hl : (lowHits G t).card = 2) :
    9 + ((fullNeighbours G t ∩ fullNeighbours G x ∩ fullNeighbours G y).card : ℤ) ≤
      ((degreeClass G 7).card : ℤ) +
      ((fullNeighbours G x ∩ fullNeighbours G y).card : ℤ) +
      neighboursIn G (degreeClass G 6) t := by
  classical
  obtain ⟨ex,dt⟩ := (mem_fullNeighbours G x t).1 (mem_inter.mp ht).1
  have ey := ((mem_fullNeighbours G y t).1 (mem_inter.mp ht).2).1
  have hsub (v : V) : fullNeighbours G t ∩ fullNeighbours G v ⊆
      G.neighborFinset t ∩ G.neighborFinset v := by
    intro w hw
    exact mem_inter.mpr ⟨(G.mem_neighborFinset t w).2 ((mem_fullNeighbours G t w).1 (mem_inter.mp hw).1).1,
      (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 (mem_inter.mp hw).2).1⟩
  have hX := (card_le_card (hsub x)).trans
    (r49c_full_quartic_common_le_two hc ey.symm dt dy ex.symm hxy.symm (by omega))
  have hY := (card_le_card (hsub y)).trans
    (r49c_full_quartic_common_le_two hc ex.symm dt dx ey.symm hxy (by omega))
  have h := collab_quartic_union_capacity hc hS dx dy ht hl
  dsimp only at h
  omega

/-- The sharp manuscript bound follows from the two sharp local
incidence inequalities; these hypotheses are explicit. -/
theorem collab_quartic_union_sharp (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y t : V} (dx : G.degree x = 4) (dy : G.degree y = 4)
    (ht : t ∈ fullNeighbours G x ∩ fullNeighbours G y)
    (hl : (lowHits G t).card = 2)
    (hx : (fullNeighbours G t ∩ fullNeighbours G x).card ≤ 1)
    (hy : (fullNeighbours G t ∩ fullNeighbours G y).card ≤ 1) :
    11 + ((fullNeighbours G t ∩ fullNeighbours G x ∩ fullNeighbours G y).card : ℤ) ≤
      ((degreeClass G 7).card : ℤ) +
      ((fullNeighbours G x ∩ fullNeighbours G y).card : ℤ) +
      neighboursIn G (degreeClass G 6) t := by
  have h := collab_quartic_union_capacity hc hS dx dy ht hl
  dsimp only at h
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.collab_quartic_union_capacity
#print axioms Main7A2.AuditSpecial.collab_quartic_union_weak
#print axioms Main7A2.AuditSpecial.collab_quartic_union_sharp
