import Main7A2.R65CSupportPool
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three three-row owners in a four-element pool necessarily
intersect pairwise, without the pair-support multigraph argument.
Their actual two-six-neighbour sets are therefore disjoint. -/
theorem r65c_three_short_owners_need_six (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) {O T : Finset V}
    (hO : O.card = 3) (hT : T.card = 4)
    (hdeg : ∀ v ∈ O, G.degree v = 5)
    (hind : ∀ v ∈ O, ∀ w, G.Adj v w → G.degree w ≠ 5)
    (hF : ∀ v ∈ O, (fullNeighbours G v).card = 3)
    (hsub : ∀ v ∈ O, fullNeighbours G v ⊆ T) :
    6 ≤ (degreeClass G 6).card := by
  classical
  let W := degreeClass G 6
  let S (v : V) := W.filter (G.Adj v)
  have hS (v : V) (hv : v ∈ O) : (S v).card=2 := by
    have h := r68_five_six_full_partition hc (hdeg v hv)
      (fun w _ h => by have := hmin w; omega) (hind v hv)
    have he : S v = (G.neighborFinset v).filter (fun w => G.degree w=6) := by
      ext w
      simp only [S,W,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
      tauto
    rw [← he,hF v hv] at h
    omega
  have hd (v u : V) (hv : v ∈ O) (hu : u ∈ O) (hne : v ≠ u) : Disjoint (S v) (S u) := by
    apply disjoint_left.mpr
    intro s hsv hsu
    obtain ⟨hsW,evs⟩ := mem_filter.mp hsv
    obtain ⟨_,eus⟩ := mem_filter.mp hsu
    have hsv6 := (mem_degreeClass G s 6).1 hsW
    obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({s}:Finset V).card < (S v).card by simp [hS v hv])
    have hts : t ≠ s := fun h => htn (by simp [h])
    obtain ⟨htW,evt⟩ := mem_filter.mp ht
    have ht6 := (mem_degreeClass G t 6).1 htW
    have hdis := r60c_two_six_disjoint_full hc (hdeg v hv) (hdeg u hu) hne
      (fun e => hind v hv u e (hdeg u hu)) hsv6 ht6 hts evs eus evt
    have hcard := card_le_card (union_subset (hsub v hv) (hsub u hu))
    rw [card_union_of_disjoint hdis,hF v hv,hF u hu,hT] at hcard
    omega
  have hPair : (↑O : Set V).PairwiseDisjoint S := by
    intro v hv u hu hne
    exact hd v u hv hu hne
  have hU : O.biUnion S ⊆ W := by
    intro w hw
    obtain ⟨v,hv,hw⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp hw).1
  have h := card_le_card hU
  rw [card_biUnion hPair] at h
  have he : ∑ v ∈ O, (S v).card = 6 := by
    calc
      _ = ∑ _v ∈ O, (2:ℕ) := sum_congr rfl hS
      _ = _ := by simp [hO]
  rw [he] at h
  exact h

/-- Every surviving isolated owner uses all four residual full rows.
A single long owner forces every other owner to be long, since its
four triple rows each contain all three isolated owners. -/
theorem r65c_five_owner_all_long (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card=5) (hd : (PairedFive G).card=2)
    (hw : (degreeClass G 6).card ≤ 4)
    {x y : V} (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    ∀ v ∈ degreeClass G 5 \ PairedFive G,
      fullNeighbours G v = degreeClass G 7 \ fullNeighbours G y := by
  classical
  let O := degreeClass G 5 \ PairedFive G
  let T := degreeClass G 7 \ fullNeighbours G y
  obtain ⟨_,_,_,hO,hT,hsub,hL⟩ := r65c_five_owner_support_pool hc hS hmin hgood ha hd e hx hy
  change O.card=3 at hO
  change T.card=4 at hT
  have hdeg (v : V) (hv : v ∈ O) : G.degree v=5 :=
    (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
  have hind (v : V) (hv : v ∈ O) (w : V) (ev : G.Adj v w) : G.degree w ≠ 5 :=
    fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,w,ev,h⟩)
  have hlong : ∃ v ∈ O, (fullNeighbours G v).card=4 := by
    by_contra hn
    have hF (v : V) (hv : v ∈ O) : (fullNeighbours G v).card=3 := by
      rcases r65c_isolated_pool_signature hc hS hmin hgood ha hd hv with h | h
      · exact False.elim (hn ⟨v,hv,h.1⟩)
      · exact h.1
    have h := r65c_three_short_owners_need_six hc hmin hO hT hdeg hind hF hsub
    omega
  obtain ⟨v,hv,hv4⟩ := hlong
  have hvT : fullNeighbours G v = T := eq_of_subset_of_card_le (hsub v hv) (by rw [hT,hv4])
  have htrip : ∀ w ∈ T, (lowHits G w).card=3 := by
    intro w hw
    rcases r65c_isolated_pool_signature hc hS hmin hgood ha hd hv with h | h
    · exact h.2 w (hvT.symm ▸ hw)
    · omega
  intro u hu
  apply eq_of_subset_of_card_le (hsub u hu)
  apply card_le_card
  intro w hw
  have hh : lowHits G w = O := eq_of_subset_of_card_le (hL w hw) (by rw [hO,htrip w hw])
  have hm : u ∈ lowHits G w := by rw [hh]; exact hu
  exact (mem_fullNeighbours G u w).2 ⟨((mem_lowHits G w u).1 hm).1.symm,
    (mem_degreeClass G w 7).1 (mem_sdiff.mp hw).1⟩

end Main7A2
#print axioms Main7A2.r65c_three_short_owners_need_six
#print axioms Main7A2.r65c_five_owner_all_long
