import Main7A2.R48CFSharedExact
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The last F configuration forces a pair of physical common
neighbours on a 4--7--4 path. No external triangle lemma is used. -/
theorem r48c_F_double_triangle (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅)
    (hall : ∀ v, G.degree v = 4 → (fullNeighbours G v).card = 4) :
    ∃ p w q : V, p ≠ q ∧ G.degree p = 4 ∧ G.degree w = 7 ∧ G.degree q = 4 ∧
      G.Adj p w ∧ G.Adj w q ∧ 2 ≤ (G.neighborFinset w ∩ G.neighborFinset q).card := by
  classical
  have hQ := r48c_F_two_quartics G hc hS hF hall
  obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp hQ
  have hp4 : G.degree p = 4 := (mem_degreeClass G p 4).1 (by rw [he]; simp)
  have hq4 : G.degree q = 4 := (mem_degreeClass G q 4).1 (by rw [he]; simp)
  have hI := r48c_F_two_shared_exact G hc hS hF hall hpq he
  let U := fullNeighbours G p ∪ fullNeighbours G q
  have hU : U.card = 6 := by
    have hh := card_union_add_card_inter (fullNeighbours G p) (fullNeighbours G q)
    rw [hall p hp4,hall q hq4,hI] at hh
    change U.card + 2 = 4 + 4 at hh
    omega
  obtain ⟨w,hw⟩ := card_pos.mp
    (show 0 < (fullNeighbours G p ∩ fullNeighbours G q).card by omega)
  obtain ⟨hwp,hwq⟩ := mem_inter.mp hw
  obtain ⟨epw,hw7⟩ := (mem_fullNeighbours G p w).1 hwp
  have eqw := ((mem_fullNeighbours G q w).1 hwq).1
  obtain ⟨_,_,hZ,hg⟩ := r48c_F_terminal G hc hS hF hall
  have hwU : w ∈ U := mem_union_left _ hwp
  have hsub : fullNeighbours G w ⊆ U.erase w := by
    intro a ha
    obtain ⟨ewa,ha7⟩ := (mem_fullNeighbours G w a).1 ha
    obtain ⟨v,hv,hav⟩ := r48c_F_full_cover G hc hS hF hZ hg ha7
    rw [he,mem_insert,mem_singleton] at hv
    refine mem_erase.mpr ⟨ewa.ne.symm,?_⟩
    rcases hv with hv | hv
    · rw [hv] at hav
      exact mem_union_left _ hav
    · rw [hv] at hav
      exact mem_union_right _ hav
  have hval := hc.vizing_adjacency epw.symm
  let T := (G.neighborFinset w).filter (fun u => G.degree u = 7 ∧ u ≠ p)
  change 8 ≤ G.degree p + T.card at hval
  have hT : T ⊆ fullNeighbours G w := by
    intro a ha
    obtain ⟨haN,ha7,_⟩ := mem_filter.mp ha
    exact (mem_fullNeighbours G w a).2 ⟨(G.mem_neighborFinset w a).1 haN,ha7⟩
  have hlow := card_le_card hT
  let B := (fullNeighbours G q).erase w
  have hB : B.card = 3 := by
    dsimp [B]
    rw [card_erase_of_mem hwq,hall q hq4]
  have hBsub : B ⊆ U.erase w := by
    intro a ha
    obtain ⟨hne,hF⟩ := mem_erase.mp ha
    exact mem_erase.mpr ⟨hne,mem_union_right _ hF⟩
  have hUnion := card_le_card (union_subset hsub hBsub)
  rw [card_erase_of_mem hwU,hU] at hUnion
  have hcount := card_union_add_card_inter (fullNeighbours G w) B
  have hI2 : 2 ≤ (fullNeighbours G w ∩ B).card := by omega
  have hISub : fullNeighbours G w ∩ B ⊆ G.neighborFinset w ∩ G.neighborFinset q := by
    intro a ha
    obtain ⟨haW,haQ⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨(G.mem_neighborFinset w a).2 ((mem_fullNeighbours G w a).1 haW).1,
      (G.mem_neighborFinset q a).2 ((mem_fullNeighbours G q a).1 (mem_erase.mp haQ).2).1⟩
  exact ⟨p,w,q,hpq,hp4,hw7,hq4,epw,eqw.symm,hI2.trans (card_le_card hISub)⟩

end Main7A2
#print axioms Main7A2.r48c_F_double_triangle
