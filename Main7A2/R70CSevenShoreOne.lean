import Main7A2.R69CSmallKernelSpanning
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- A closed six-row in a seven-vertex shore is universal on the other six. -/
theorem r70c_closed_six_universal {H : SimpleGraph V} [DecidableRel H.Adj]
    {B : Finset V} (hB : B.card=7) {v : V} (hv : v ∈ B)
    (hd : H.degree v=6) (hz : neighboursIn H (univ \ B) v=0) :
    ∀ w ∈ B, w ≠ v → H.Adj v w := by
  classical
  have hz' := hz
  rw [r35c_neighboursIn_card] at hz'
  have hs : H.neighborFinset v ⊆ B.erase v := by
    intro w hw
    have e := (H.mem_neighborFinset v w).1 hw
    refine mem_erase.mpr ⟨e.ne.symm,?_⟩
    by_contra hn
    have hm : w ∈ (univ \ B).filter (H.Adj v) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,e⟩
    have h := card_pos.mpr (show ((univ \ B).filter (H.Adj v)).Nonempty from ⟨w,hm⟩)
    omega
  have he := eq_of_subset_of_card_le hs (by
    rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem hv,hB,hd])
  intro w hw hne
  exact (H.mem_neighborFinset v w).1 (he.symm ▸ mem_erase.mpr ⟨hne,hw⟩)

theorem r70c_full_row_cut_bound (B : Finset V) {v : V}
    (hv : v ∈ B.filter (fun w => G.degree w=7)) :
    neighboursIn (G.deleteEdges M.edgeSet) (degreeClass G 7) v + 1 ≤
      ((B.filter (fun w => G.degree w=7)).card:ℤ) +
        neighboursIn (G.deleteEdges M.edgeSet) (univ \ B) v := by
  classical
  let H := G.deleteEdges M.edgeSet
  let Q := B.filter (fun w => G.degree w=7)
  let C := univ \ B
  have hs : degreeClass G 7 ⊆ Q ∪ C := by
    intro w hw
    by_cases h : w ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_degreeClass G w 7).1 hw⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hdis : Disjoint Q C := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact (mem_sdiff.mp hw').2 (mem_filter.mp hw).1
  have h := SixSupport.nin_mono H hs v
  rw [neighboursIn_disjoint_union H hdis] at h
  have hh := r77_nin_self_le (G := H) Q hv
  change neighboursIn H (degreeClass G 7) v + 1 ≤ (Q.card:ℤ)+neighboursIn H C v
  omega

/-- Seven omitted vertices under a perfect matching: the one-full case. -/
theorem r70c_seven_shore_one_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsPerfectMatching) {B : Finset V} (hB : B.card=7)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B))
    (hq : (B.filter (fun v => G.degree v=7)).card=1) : False := by
  classical
  let H := G.deleteEdges M.edgeSet
  let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
  let Q := B.filter (fun v => G.degree v=7)
  let C := univ \ B
  have hcover (v : V) : v ∈ M.verts := by
    obtain ⟨w,e,_⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hm v
    exact M.edge_vert e
  have hu : (univ.filter (fun v : V => v ∉ M.verts)).card=0 := by simp [hcover]
  have hTB : T ⊆ B := filter_subset _ _
  have hQB : Q ⊆ B := filter_subset _ _
  have hdis : Disjoint T Q := by
    apply disjoint_left.mpr
    intro v hv hw
    have h5 := (mem_filter.mp hv).2.1
    have h7 := (mem_filter.mp hw).2
    omega
  have hb := r69c_dense_shore_budget hc hS hmin hm.1 (fun v _ => hcover v) B hdense
  change (Q.card:ℤ)+edgesBetween H B C+1 ≤ (T.card:ℤ)+_ at hb
  change Q.card=1 at hq
  rw [hq,hu] at hb
  norm_num at hb
  have hnn := r77_edges_nonneg (G := H) B C
  have ht2 : 2 ≤ T.card := by omega
  have hdeg (v : V) (hv : v ∈ T) : H.degree v=4 := by
    have h := degree_deletePerfectMatching hm v
    have h5 := (mem_filter.mp hv).2.1
    change H.degree v+1=G.degree v at h
    omega
  have hfull (v : V) : neighboursIn H (degreeClass G 7) v ≤ 1+neighboursIn H C v := by
    have h := r69c_full_neighbours_cut_bound (M := M) B v
    change neighboursIn H (degreeClass G 7) v ≤ (Q.card:ℤ)+neighboursIn H C v at h
    rw [hq] at h
    exact h
  have hpositive (v : V) (hv : v ∈ B) : 0 ≤ neighboursIn H C v := SixSupport.nin_nonneg H C v
  have hcut (v : V) (hv : v ∈ B) : neighboursIn H C v ≤ edgesBetween H B C :=
    single_le_sum hpositive hv
  by_cases ht4 : 4 ≤ T.card
  · have hr := card_sdiff_add_card_eq_card hTB
    have hp (v : V) (hv : v ∈ T) : (1:ℤ) ≤ neighboursIn H C v := by
      by_contra hn
      have h := hdeg v hv
      have hsplit := neighboursIn_sdiff_add H (subset_univ B) v
      rw [neighboursIn_univ] at hsplit
      change neighboursIn H C v+neighboursIn H B v=(H.degree v:ℤ) at hsplit
      have hsplit' := neighboursIn_sdiff_add H hTB v
      have hcap := r77_nin_le_card (G := H) (B \ T) v
      have hpos : 0 < neighboursIn H T v := by omega
      rw [r35c_neighboursIn_card] at hpos
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T.filter (H.Adj v)).card by omega)
      obtain ⟨hwT,e⟩ := mem_filter.mp hw
      have hh := r69c_retained_full_two hc hm.1 (SimpleGraph.deleteEdges_adj.mp e).1
        (mem_filter.mp hwT).2.1
      change 2 ≤ neighboursIn H (degreeClass G 7) v at hh
      have hbound := hfull v
      omega
    have hs := sum_le_sum (s := T) hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change (T.card:ℤ) ≤ edgesBetween H T C at hs
    have h' := SixSupport.edges_mono H hTB (subset_refl C)
    omega
  · by_cases ht3 : T.card=3
    · have hzv : ∃ v ∈ T, neighboursIn H C v=0 := by
        by_contra hn
        have hp (v : V) (hv : v ∈ T) : (1:ℤ) ≤ neighboursIn H C v := by
          have hne : neighboursIn H C v ≠ 0 := fun h => hn ⟨v,hv,h⟩
          have h := hpositive v (hTB hv)
          omega
        have hs := sum_le_sum (s := T) hp
        simp only [sum_const,nsmul_eq_mul,mul_one] at hs
        change (T.card:ℤ) ≤ edgesBetween H T C at hs
        have h' := SixSupport.edges_mono H hTB (subset_refl C)
        omega
      obtain ⟨v,hv,hz⟩ := hzv
      have hv5 := (mem_filter.mp hv).2.1
      have hTzero : neighboursIn H T v=0 := by
        by_contra hn
        have h := SixSupport.nin_nonneg H T v
        rw [r35c_neighboursIn_card] at hn h
        obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T.filter (H.Adj v)).card by omega)
        obtain ⟨hwT,e⟩ := mem_filter.mp hw
        have hh := r69c_retained_full_two hc hm.1 (SimpleGraph.deleteEdges_adj.mp e).1
          (mem_filter.mp hwT).2.1
        change 2 ≤ neighboursIn H (degreeClass G 7) v at hh
        have hbound := hfull v
        omega
      have hs := neighboursIn_sdiff_add H (subset_univ B) v
      rw [neighboursIn_univ] at hs
      change neighboursIn H C v + neighboursIn H B v = (H.degree v:ℤ) at hs
      have hs' := neighboursIn_sdiff_add H hTB v
      have h4 := hdeg v hv
      have hr := card_sdiff_add_card_eq_card hTB
      have hR4 : (B \ T).card=4 := by omega
      have hrow : neighboursIn H (B \ T) v=4 := by omega
      have hrow' := hrow
      rw [r35c_neighboursIn_card] at hrow'
      have he : (B \ T).filter (H.Adj v)=B \ T :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [hR4]; omega)
      let R := (B \ T) \ Q
      have hQR : Q ⊆ B \ T := by
        intro w hw
        exact mem_sdiff.mpr ⟨hQB hw,fun ht => disjoint_left.mp hdis ht hw⟩
      have hR3 : R.card=3 := by
        change ((B \ T) \ Q).card=3
        rw [card_sdiff_of_subset hQR,hR4,hq]
      have hRsub : R ⊆ B := sdiff_subset.trans sdiff_subset
      have hp (w : V) (hw : w ∈ R) : (1:ℤ) ≤ neighboursIn H C w := by
        have hw' : w ∈ B \ T := (mem_sdiff.mp hw).1
        have e := (mem_filter.mp (he.symm ▸ hw')).2
        have hh := r69c_retained_full_two hc hm.1 (SimpleGraph.deleteEdges_adj.mp e).1.symm hv5
        change 2 ≤ neighboursIn H (degreeClass G 7) w at hh
        have hbound := hfull w
        omega
      have hh := sum_le_sum (s := R) hp
      simp only [sum_const,nsmul_eq_mul,mul_one] at hh
      change (R.card:ℤ) ≤ edgesBetween H R C at hh
      have h' := SixSupport.edges_mono H hRsub (subset_refl C)
      omega
    · have ht : T.card=2 := by omega
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
      have hvB := hQB hv
      have hwB := hTB hw
      have hne : w ≠ v := fun h => disjoint_left.mp hdis hw (h.symm ▸ hv)
      have hv7 := (mem_filter.mp hv).2
      have hvd := degree_deletePerfectMatching hm v
      change H.degree v+1=G.degree v at hvd
      have hz : neighboursIn H C v=0 := by
        have h := hcut v hvB
        have h' := hpositive v hvB
        omega
      have e := r70c_closed_six_universal hB hvB (by omega : H.degree v=6) hz w hwB hne
      have hh := r69c_retained_full_two hc hm.1 (SimpleGraph.deleteEdges_adj.mp e).1 (mem_filter.mp hw).2.1
      change 2 ≤ neighboursIn H (degreeClass G 7) v at hh
      have hbound := hfull v
      omega

end Main7A2
#print axioms Main7A2.r70c_closed_six_universal
#print axioms Main7A2.r70c_full_row_cut_bound
#print axioms Main7A2.r70c_seven_shore_one_full
