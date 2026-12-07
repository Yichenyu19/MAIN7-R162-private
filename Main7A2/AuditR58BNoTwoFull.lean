import Main7A2.AuditR58ThreeSixPrivateCommon
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_two_full_private_exists (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 5)
    (hf : (fullNeighbours G y).card = 2)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4) :
    ∃ w ∈ fullNeighbours G y, lowHits G w = {y} := by
  classical
  have hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5 := by
    intro v e hv
    have hval := hc.vizing_adjacency e
    let A := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ v)
    change 8 ≤ G.degree v + A.card at hval
    have hsub : A ⊆ fullNeighbours G y := by
      intro w hw
      obtain ⟨hm,h7,_⟩ := mem_filter.mp hw
      exact (mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hm,h7⟩
    have h := card_le_card hsub
    omega
  let F := fullNeighbours G y
  have hF : F.card = 2 := hf
  let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
  have he : F ∪ S = G.neighborFinset y := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with h | h
      · exact (G.mem_neighborFinset y v).2 ((mem_fullNeighbours G y v).1 h).1
      · exact (mem_filter.mp h).1
    · intro h
      have ev := (G.mem_neighborFinset y v).1 h
      have hsum := critical_adj_degree_sum G hc ev
      have hmax := hc.max_degree_le v
      have hne4 := hn4 v ev
      have hne5 := hn5 v ev
      have hd : G.degree v = 6 ∨ G.degree v = 7 := by omega
      rcases hd with hd | hd
      · exact mem_union_right _ (mem_filter.mpr ⟨h,hd⟩)
      · exact mem_union_left _ ((mem_fullNeighbours G y v).2 ⟨ev,hd⟩)
  have hd : Disjoint F S := by
    apply disjoint_left.mpr
    intro v hv hs
    have h7 := ((mem_fullNeighbours G y v).1 hv).2
    have h6 := (mem_filter.mp hs).2
    omega
  have hcFS := congrArg Finset.card he
  rw [card_union_of_disjoint hd,SimpleGraph.card_neighborFinset_eq_degree,hy] at hcFS
  obtain ⟨x,hxS⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨s,hsS,hsn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < S.card by simp; omega)
  have hsx : s ≠ x := fun h => hsn (by simp [h])
  obtain ⟨hxN,hx⟩ := mem_filter.mp hxS
  obtain ⟨hsN,hs⟩ := mem_filter.mp hsS
  have eyx := (G.mem_neighborFinset y x).1 hxN
  have eys := (G.mem_neighborFinset y s).1 hsN
  have l := (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  obtain ⟨t,htS,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,s} : Finset V).card < S.card by rw [card_pair hsx.symm]; omega)
  have htx : t ≠ x := fun h => htn (by simp [h])
  have hts : t ≠ s := fun h => htn (by simp [h])
  obtain ⟨htN,ht⟩ := mem_filter.mp htS
  have eyt := (G.mem_neighborFinset y t).1 htN
  have j := (fanRoot_adj_of_ne eyt.symm htx eyt.ne.symm).symm
  exact three_six_private_exists hc (show TwoSixRoot G x y s t from
    ⟨eyx.symm,hx,hy,hs,ht,hsx,htx,hts.symm,l,j⟩)



theorem B_equality_no_two_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {b y : V} (hb : b ∈ clmzB G) (hy : G.degree y = 5) :
    (fullNeighbours G y).card ≠ 2 := by
  intro h
  obtain ⟨w,hw,hL⟩ := five_two_full_private_exists hc hy h
    (B_equality_five_signature hc hS hb hy).1
  have hm := (five_receiver_iff_one_on_edge hc hy hw).2 (by simp [hL])
  rw [(B_equality_no_C_or_P hc hS hb).2] at hm
  simp at hm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_two_full_private_exists
#print axioms Main7A2.AuditSpecial.B_equality_no_two_full
