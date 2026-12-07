import Main7A2.R45CNoFiveQuarticTypes
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
/-- Two distinct quartics cannot share a six neighbour in the
two-clean terminal; in fact all four mandatory full neighbours
of such a six vertex would be clean. -/
theorem r45c_six_no_two_quartics (hc : SevenCritical G)
    (hz : (ActualClean G).card ≤ 2)
    {v u s : V} (hv : G.degree v = 4) (hu : G.degree u = 4)
    (hs : G.degree s = 6) (hvu : v ≠ u)
    (evs : G.Adj v s) (eus : G.Adj u s) : False := by
  classical
  let R : SixFourRoot G v s := ⟨evs,hv,hs⟩
  let R' : SixFourRoot G u s := ⟨eus,hu,hs⟩
  have hvlow := r40c_six_second_quartic_good hc R hu hvu.symm eus.symm
  have hulow := r40c_six_second_quartic_good hc R' hv hvu evs.symm
  have hsub : fullNeighbours G s ⊆ ActualClean G := by
    intro w hw
    have hw7 := ((mem_fullNeighbours G s w).1 hw).2
    have hL : lowHits G w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hv' := mem_singleton.mp (hvlow w hw hz)
      have hu' := mem_singleton.mp (hulow w hw hz)
      exact hvu (hv'.symm.trans hu')
    exact mem_filter.mpr ⟨mem_univ _,hw7,by rw [hL,card_empty]⟩
  have hle := card_le_card hsub
  have hval := hc.vizing_adjacency evs.symm
  let F := (G.neighborFinset s).filter (fun w => G.degree w = 7 ∧ w ≠ v)
  change 8 ≤ G.degree v + F.card at hval
  have hF : F ⊆ fullNeighbours G s := by
    intro w hw
    obtain ⟨hm,hw7,_⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G s w).2 ⟨(G.mem_neighborFinset s w).1 hm,hw7⟩
  have hFcard := card_le_card hF
  omega

end Main7A2.AuditSpecial

namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

def TwoSixQuartics : Finset V :=
  (degreeClass G 4).filter (fun v => (fullNeighbours G v).card = 2)

def TwoSixQuarticLeaves : Finset V :=
  (degreeClass G 6).filter (fun s => ∃ v ∈ TwoSixQuartics G, G.Adj v s)

theorem r45c_two_six_quartic_leaf_count (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    (TwoSixQuarticLeaves G).card = 2*(TwoSixQuartics G).card := by
  classical
  let H := TwoSixQuartics G
  let W := TwoSixQuarticLeaves G
  have hH (v : V) (hv : v ∈ H) : neighboursIn G W v = 2 := by
    obtain ⟨hv4,hf⟩ := mem_filter.mp hv
    have hd := (mem_degreeClass G v 4).1 hv4
    let N := G.neighborFinset v
    have hsub : fullNeighbours G v ⊆ N := by
      intro w hw
      exact (G.mem_neighborFinset v w).2 ((mem_fullNeighbours G v w).1 hw).1
    have he : W.filter (G.Adj v) = N \ fullNeighbours G v := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwW,ew⟩ := mem_filter.mp hw
        have h6 := (mem_degreeClass G w 6).1 (mem_filter.mp hwW).1
        exact mem_sdiff.mpr ⟨(G.mem_neighborFinset v w).2 ew,
          fun h => by have h7 := ((mem_fullNeighbours G v w).1 h).2; omega⟩
      · intro hw
        obtain ⟨hwN,hwF⟩ := mem_sdiff.mp hw
        have e := (G.mem_neighborFinset v w).1 hwN
        have hsum := critical_adj_degree_sum G hc e
        have hmax := hc.max_degree_le w
        have hn5 : G.degree w ≠ 5 := fun h => r44c_no_tight45 G hc hS hd h e
        have hn7 : G.degree w ≠ 7 := fun h => hwF ((mem_fullNeighbours G v w).2 ⟨e,h⟩)
        have h6 : G.degree w = 6 := by omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G w 6).2 h6,v,hv,e⟩,e⟩
    rw [r35c_neighboursIn_card,he,card_sdiff_of_subset hsub]
    change N.card = 4 at hd
    rw [hd,hf]
    norm_num
  have hW (s : V) (hs : s ∈ W) : neighboursIn G H s = 1 := by
    obtain ⟨hs6,v,hv,e⟩ := mem_filter.mp hs
    have h6 := (mem_degreeClass G s 6).1 hs6
    have hpos := card_pos.mpr (show (H.filter (G.Adj s)).Nonempty from
      ⟨v,mem_filter.mpr ⟨hv,e.symm⟩⟩)
    have hle : (H.filter (G.Adj s)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨haH,ea⟩ := mem_filter.mp ha
      obtain ⟨hbH,eb⟩ := mem_filter.mp hb
      by_contra hn
      exact r45c_six_no_two_quartics hc (r43c_ordinary_clean_le_two G hc hS)
        ((mem_degreeClass G a 4).1 (mem_filter.mp haH).1)
        ((mem_degreeClass G b 4).1 (mem_filter.mp hbH).1) h6 hn ea.symm eb.symm
    rw [r35c_neighboursIn_card]
    omega
  have hl : edgesBetween G H W = 2*(H.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hH]
    simp [mul_comm]
  have hr : edgesBetween G W H = (W.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hW]
    simp
  rw [edgesBetween_comm G H W] at hl
  change W.card = 2*H.card
  omega

theorem r45c_no_five_clean_joint (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) :
    3*(degreeClass G 3).card + 2*(TwoSixQuartics G).card ≤
      7*(ActualClean G).card := by
  classical
  let L := privateCubicSupports G
  let W := TwoSixQuarticLeaves G
  let Z := ActualClean G
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,v,hv,_⟩ := mem_filter.mp hw
    have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [hF] at hm
    simp at hm
  have hL : (L.card:ℤ) ≤ edgesBetween G L Z := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun v hv => r35c_private_cubic_receiver G hc hv)
    rw [hP,union_empty] at h
    simpa [Z] using h
  have hW : (W.card:ℤ) ≤ edgesBetween G W Z := by
    unfold edgesBetween
    have hh (s : V) (hs : s ∈ W) : 1 ≤ neighboursIn G Z s := by
      obtain ⟨hs6,v,hv,e⟩ := mem_filter.mp hs
      obtain ⟨hv4,hf⟩ := mem_filter.mp hv
      exact r39c_two_full_quartic_six_has_clean G hc ((mem_degreeClass G v 4).1 hv4)
        ((mem_degreeClass G s 6).1 hs6) e hf
    simpa [Z] using sum_le_sum (s := W) hh
  have hdis : Disjoint L W := by
    apply disjoint_left.mpr
    intro v hv hw
    have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp (mem_sdiff.mp hv).1).1
    have h6 := (mem_degreeClass G v 6).1 (mem_filter.mp hw).1
    omega
  have hcap : edgesBetween G Z (L ∪ W) ≤ 7*(Z.card:ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7:ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : (L ∪ W).filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  rw [edgesBetween_comm G Z (L ∪ W)] at hcap
  have he : edgesBetween G (L ∪ W) Z = edgesBetween G L Z + edgesBetween G W Z := by
    unfold edgesBetween
    exact sum_union hdis
  rw [he] at hcap
  have hLcard := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hLcard
  change L.card + 0 = 3*(degreeClass G 3).card at hLcard
  have hWcard := r45c_two_six_quartic_leaf_count G hc hS
  change W.card = 2*(TwoSixQuartics G).card at hWcard
  change 3*(degreeClass G 3).card + 2*(TwoSixQuartics G).card ≤ 7*Z.card
  omega

end Main7A2
#print axioms Main7A2.AuditSpecial.r45c_six_no_two_quartics
#print axioms Main7A2.r45c_two_six_quartic_leaf_count
#print axioms Main7A2.r45c_no_five_clean_joint
