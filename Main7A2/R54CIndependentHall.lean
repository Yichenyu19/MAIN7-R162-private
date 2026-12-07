import Main7A2.R53CSmallEvenClosed
import Main7.HallTransfer

open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

/-- Physical Hall row and column capacities in the A2 independent
minimum-five branch. -/
theorem r54c_independent_five_hall_capacities (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    (∀ a ∈ degreeClass G 5, 5 ≤ ((degreeClass G 7).bipartiteAbove G.Adj a).card) ∧
    (∀ q ∈ degreeClass G 7, ((degreeClass G 5).bipartiteBelow G.Adj q).card ≤ 4) := by
  constructor
  · intro a ha
    have ha5 := (mem_degreeClass G a 5).1 ha
    have he : (degreeClass G 7).bipartiteAbove G.Adj a = G.neighborFinset a := by
      ext v
      rw [mem_bipartiteAbove,G.mem_neighborFinset]
      constructor
      · exact And.right
      · intro e
        have h5 : G.degree v ≠ 5 := fun h => hind a v ha5 h e
        have hv7 : G.degree v = 7 := by have h := hmin v; have h' := hc.max_degree_le v; have h'' := h6 v; omega
        exact ⟨(mem_degreeClass G v 7).2 hv7,e⟩
    rw [he,SimpleGraph.card_neighborFinset_eq_degree,ha5]
  · intro q hq
    let T := (degreeClass G 5).bipartiteBelow G.Adj q
    by_cases ht : T.Nonempty
    · obtain ⟨a,ha⟩ := ht
      obtain ⟨ha5,e⟩ := mem_bipartiteBelow G.Adj |>.mp ha
      have hbound := full_lowHits_bound G hc ((mem_degreeClass G q 7).1 hq) e.symm
      have hd := (mem_degreeClass G a 5).1 ha5
      have hs : T ⊆ lowHits G q := by
        intro v hv
        obtain ⟨hv5,ev⟩ := mem_bipartiteBelow G.Adj |>.mp hv
        exact (mem_lowHits G q v).2 ⟨ev.symm,by have h := (mem_degreeClass G v 5).1 hv5; omega⟩
      have hcard := card_le_card hs
      change T.card ≤ 4
      omega
    · change T.card ≤ 4
      rw [not_nonempty_iff_eq_empty.mp ht]
      simp

/-- The independent large-order Hall clause, with exactly the
saturated four-by-five exclusion still exposed as a premise. -/
theorem r54c_independent_five_matching_of_no_common_five (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (hNo : ∀ X ⊆ degreeClass G 5, ∀ Y ⊆ degreeClass G 7,
      X.card = 4 → Y.card = 5 → ¬ (∀ a ∈ X, ∀ q ∈ Y, G.Adj a q)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  let A := degreeClass G 5
  let Q := degreeClass G 7
  obtain ⟨hA,hQ⟩ := r54c_independent_five_hall_capacities hc hmin h6 hind
  have hFour := d5_four_support_of_no_common_five hA hNo
  have hDis : Disjoint A Q := by
    apply disjoint_left.mpr
    intro v hv hv'
    have h := (mem_degreeClass G v 5).1 hv
    have h' := (mem_degreeClass G v 7).1 hv'
    omega
  have hCover : A ∪ Q = univ := by
    ext v
    simp only [A,Q,mem_union,mem_degreeClass,mem_univ,iff_true]
    have h := hmin v
    have h' := hc.max_degree_le v
    have h'' := h6 v
    omega
  have hFive : FiveVertices G = A := by
    ext v
    simp [FiveVertices,A]
  have hSize : Q.card = A.card + 2 := by
    have h := (r51c_min_five_profile G hc hS hmin).1
    rw [hFive] at h
    exact h
  obtain ⟨x,hx⟩ := hc.has_degree_seven
  have hxQ : x ∈ Q := (mem_degreeClass G x 7).2 hx
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx]; decide)
  have ht := full_count_two G hc ((G.mem_neighborFinset x z).1 hz)
  rw [r35c_neighboursIn_card] at ht
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((degreeClass G 7).filter (G.Adj x)).card by omega)
  obtain ⟨hyQ,exy⟩ := mem_filter.mp hy
  obtain ⟨M,hM,_,_⟩ := d5_exists_perfect_matching_with_edge hDis hCover hSize hxQ hyQ exy hA hQ hFour
  exact ⟨M,hM⟩

end Main7A2
#print axioms Main7A2.r54c_independent_five_hall_capacities
#print axioms Main7A2.r54c_independent_five_matching_of_no_common_five
