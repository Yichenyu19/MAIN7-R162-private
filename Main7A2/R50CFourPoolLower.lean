import Main7A2.R50CRemoteCubicCounts
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r50c_unique_quartic_full_partition (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) {p : V} (hp : G.degree p = 4)
    (hQ : degreeClass G 4 = {p}) :
    degreeClass G 7 = (fullNeighbours G p ∪ ActualClean G) ∪ privateCubicSupports G := by
  classical
  ext w
  constructor
  · intro hw
    have hw7 := (mem_degreeClass G w 7).1 hw
    by_cases h : (lowHits G w).card = 0
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hw7,h⟩))
    obtain ⟨v,hv⟩ := card_ne_zero.mp h
    obtain ⟨ewv,hv5⟩ := (mem_lowHits G w v).1 hv
    have hmin := r68_ordinary_min_degree hc hS v
    have hn5 : G.degree v ≠ 5 := by
      intro h
      have hmem : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hF] at hmem
      simp at hmem
    by_cases hv3 : G.degree v = 3
    · have hm : v ∈ (degreeClass G 3).filter (G.Adj w) :=
        mem_filter.mpr ⟨(mem_degreeClass G v 3).2 hv3,ewv⟩
      have hpos := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj w)).Nonempty from ⟨v,hm⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,?_⟩)
      · rw [r35c_neighboursIn_card]; omega
      · rw [r67_C_empty_low_excess hc hS]; simp
    · have hv4 : G.degree v = 4 := by omega
      have hm := (mem_degreeClass G v 4).2 hv4
      rw [hQ,mem_singleton] at hm
      subst v
      exact mem_union_left _ (mem_union_left _ ((mem_fullNeighbours G p w).2 ⟨ewv.symm,hw7⟩))
  · intro hw
    rcases mem_union.mp hw with h | h
    · rcases mem_union.mp h with h | h
      · exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G p w).1 h).2
      · exact (mem_degreeClass G w 7).2 (mem_filter.mp h).2.1
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1

theorem r50c_pool_cubic_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {U : Finset V} (hU : degreeClass G 7 = U ∪ privateCubicSupports G)
    {y : V} (hy : y ∈ privateCubicSupports G) :
    2 ≤ (U.filter (G.Adj y)).card ∧
      ((degreeClass G 3).card = 1 → 3 ≤ (U.filter (G.Adj y)).card) := by
  classical
  obtain ⟨x,hx,e,hy7,hL⟩ := r50c_private_cubic_owner G hc hS hy
  let A := U.filter (G.Adj y)
  let B := (G.neighborFinset x).erase y
  let T := RemoteCubicNeighbours G x y
  let W := (degreeClass G 6).filter (G.Adj y)
  have hB : B.card = 2 := by
    dsimp [B]
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 e),SimpleGraph.card_neighborFinset_eq_degree,hx]
  obtain ⟨hT,hTW⟩ := r50c_remote_cubic_counts G hc hS hx hy7 e
  have hW : W.card ≤ 1 := by
    let F := (degreeClass G 7).filter (G.Adj y)
    have hval := full_count_val G hc e.symm
    rw [r35c_neighboursIn_card,hx] at hval
    have hsub : F ∪ W ⊆ (G.neighborFinset y).erase x := by
      intro v hv
      rcases mem_union.mp hv with hv | hv
      · obtain ⟨hv7,ev⟩ := mem_filter.mp hv
        have hd := (mem_degreeClass G v 7).1 hv7
        exact mem_erase.mpr ⟨fun h => by rw [h,hx] at hd; omega,(G.mem_neighborFinset y v).2 ev⟩
      · obtain ⟨hv6,ev⟩ := mem_filter.mp hv
        have hd := (mem_degreeClass G v 6).1 hv6
        exact mem_erase.mpr ⟨fun h => by rw [h,hx] at hd; omega,(G.mem_neighborFinset y v).2 ev⟩
    have hd : Disjoint F W := by
      apply disjoint_left.mpr
      intro v hv hw
      have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp hv).1
      have h6 := (mem_degreeClass G v 6).1 (mem_filter.mp hw).1
      omega
    have h := card_le_card hsub
    rw [card_union_of_disjoint hd,card_erase_of_mem ((G.mem_neighborFinset y x).2 e.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hy7] at h
    change 8 ≤ (3:ℤ) + F.card at hval
    omega
  have hsum : T.card + W.card ≤ 2 := by
    by_cases hz : W.card = 0
    · change T.card ≤ 2 at hT
      omega
    · obtain ⟨s,hs⟩ := card_ne_zero.mp hz
      obtain ⟨hs6,es⟩ := mem_filter.mp hs
      have h := hTW s ((mem_degreeClass G s 6).1 hs6) es
      change T.card ≤ 1 at h
      omega
  have hcover : G.neighborFinset y ⊆ ((A ∪ B) ∪ T) ∪ (W ∪ {x}) := by
    intro v hv
    have eyv := (G.mem_neighborFinset y v).1 hv
    have hmax := hc.max_degree_le v
    by_cases hlow : G.degree v ≤ 5
    · have hm := (mem_lowHits G y v).2 ⟨eyv,hlow⟩
      rw [hL,mem_singleton] at hm
      exact mem_union_right _ (mem_union_right _ (mem_singleton.mpr hm))
    by_cases hv6 : G.degree v = 6
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,eyv⟩))
    have hv7 : G.degree v = 7 := by omega
    have hm := (mem_degreeClass G v 7).2 hv7
    rw [hU] at hm
    rcases mem_union.mp hm with hvU | hvL
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hvU,eyv⟩)))
    · by_cases h : G.Adj x v
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_erase.mpr ⟨eyv.ne.symm,(G.mem_neighborFinset x v).2 h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hvL,eyv,h⟩))
  have h := card_le_card hcover
  rw [SimpleGraph.card_neighborFinset_eq_degree,hy7] at h
  have h1 := card_union_le ((A ∪ B) ∪ T) (W ∪ {x})
  have h2 := card_union_le (A ∪ B) T
  have h3 := card_union_le A B
  have h4 := card_union_le W ({x}:Finset V)
  rw [card_singleton] at h4
  refine ⟨by change 2 ≤ A.card; omega,?_⟩
  intro hg
  have hzero : T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hvL,_,hn⟩ := mem_filter.mp hv
    obtain ⟨z,hz,ezv,_,_⟩ := r50c_private_cubic_owner G hc hS hvL
    have hsub : ({x,z}:Finset V) ⊆ degreeClass G 3 := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with he | he
      · rw [he]; exact (mem_degreeClass G x 3).2 hx
      · rw [he]; exact (mem_degreeClass G z 3).2 hz
    have hn' : x ≠ z := fun h => hn (h ▸ ezv)
    have hh := card_le_card hsub
    rw [card_pair hn',hg] at hh
    omega
  have hT0 : T.card = 0 := by rw [hzero]; simp
  change 3 ≤ A.card
  omega

end Main7A2
#print axioms Main7A2.r50c_unique_quartic_full_partition
#print axioms Main7A2.r50c_pool_cubic_lower
