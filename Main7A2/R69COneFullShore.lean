import Main7A2.R69CSmallShoreCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

/-- Retained original full neighbours split into the omitted full
vertices and the actual cut. -/
theorem r69c_full_neighbours_cut_bound (B : Finset V) (v : V) :
    neighboursIn (G.deleteEdges M.edgeSet) (degreeClass G 7) v ≤
      ((B.filter (fun w => G.degree w=7)).card:ℤ) +
        neighboursIn (G.deleteEdges M.edgeSet) (univ \ B) v := by
  classical
  let H := G.deleteEdges M.edgeSet
  let Q := B.filter (fun w => G.degree w=7)
  let C := univ \ B
  have hsub : degreeClass G 7 ⊆ Q ∪ C := by
    intro w hw
    by_cases h : w ∈ B
    · exact mem_union_left _ (mem_filter.mpr ⟨h,(mem_degreeClass G w 7).1 hw⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have hdis : Disjoint Q C := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact (mem_sdiff.mp hw').2 (mem_filter.mp hw).1
  have h := SixSupport.nin_mono H hsub v
  rw [neighboursIn_disjoint_union H hdis] at h
  have hh := r77_nin_le_card (G := H) Q v
  change neighboursIn H (degreeClass G 7) v ≤ (Q.card:ℤ)+neighboursIn H C v
  omega

/-- The one-full case for an omitted shore of order at most six.
The final two-owner case uses any actual retained nonfull neighbour. -/
theorem r69c_one_full_small_shore_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    {B : Finset V} (hsmall : B.card ≤ 6)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B))
    (hq : (B.filter (fun v => G.degree v=7)).card=1) : False := by
  classical
  let H := G.deleteEdges M.edgeSet
  let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
  let Q := B.filter (fun v => G.degree v=7)
  let C := univ \ B
  change Q.card=1 at hq
  have hTB : T ⊆ B := filter_subset _ _
  have hQB : Q ⊆ B := filter_subset _ _
  have hdis : Disjoint T Q := by
    apply disjoint_left.mpr
    intro v hv hw
    have h5 := (mem_filter.mp hv).2.1
    have h7 := (mem_filter.mp hw).2
    omega
  have hb := r69c_dense_shore_budget hc hS hmin hm hcover B hdense
  change (Q.card:ℤ)+edgesBetween H B C+1 ≤ (T.card:ℤ)+_ at hb
  have hf := r69c_shore_full_cut hm hcover B
  change (Q.card:ℤ)*(7-(B.card:ℤ)) ≤ edgesBetween H Q C at hf
  rw [hq] at hb hf
  norm_num at hb hf
  have hmono := SixSupport.edges_mono H hQB (subset_refl C)
  have ht2 : 2 ≤ T.card := by omega
  have hdeg (v : V) (hv : v ∈ T) : H.degree v=4 := by
    obtain ⟨_,hv5,hvm⟩ := mem_filter.mp hv
    have h := r69c_matching_degree hm v
    rw [if_pos hvm,hv5] at h
    change H.degree v+1=5 at h
    omega
  have hfull (v : V) : neighboursIn H (degreeClass G 7) v ≤
      1+neighboursIn H C v := by
    have h := r69c_full_neighbours_cut_bound (M := M) B v
    change neighboursIn H (degreeClass G 7) v ≤ (Q.card:ℤ)+neighboursIn H C v at h
    rw [hq] at h
    exact h
  by_cases ht3 : 3 ≤ T.card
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
      have hh := r69c_retained_full_two hc hm (SimpleGraph.deleteEdges_adj.mp e).1
        (mem_filter.mp hwT).2.1
      change 2 ≤ neighboursIn H (degreeClass G 7) v at hh
      have hbound := hfull v
      omega
    have hs := sum_le_sum (s := T) hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change (T.card:ℤ) ≤ edgesBetween H T C at hs
    have he : edgesBetween H (T ∪ Q) C = edgesBetween H T C+edgesBetween H Q C := by
      unfold edgesBetween
      exact sum_union hdis
    have h' := SixSupport.edges_mono H (union_subset hTB hQB) (subset_refl C)
    rw [he] at h'
    omega
  · have ht : T.card=2 := by omega
    have hcut := r76_edgesBetween_sdiff_add (G := H) hQB C
    have hz : edgesBetween H (B \ Q) C=0 := by
      have hn := r77_edges_nonneg (G := H) (B \ Q) C
      omega
    have hzero (v : V) (hv : v ∈ B \ Q) : neighboursIn H C v=0 := by
      have hh := single_le_sum (fun u _ => SixSupport.nin_nonneg H C u) hv
      change neighboursIn H C v ≤ edgesBetween H (B \ Q) C at hh
      have hn := SixSupport.nin_nonneg H C v
      omega
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    have hvB : v ∈ B \ Q := mem_sdiff.mpr ⟨hTB hv,fun h => disjoint_left.mp hdis hv h⟩
    have hv4 := hdeg v hv
    have hv5 := (mem_filter.mp hv).2.1
    have hsplit := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ] at hsplit
    change neighboursIn H C v+neighboursIn H B v=(H.degree v:ℤ) at hsplit
    have hsplit' := neighboursIn_sdiff_add H hQB v
    have hcap := r77_nin_le_card (G := H) Q v
    have hzv := hzero v hvB
    have hpos : 0 < neighboursIn H (B \ Q) v := by omega
    rw [r35c_neighboursIn_card] at hpos
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((B \ Q).filter (H.Adj v)).card by omega)
    obtain ⟨hwB,e⟩ := mem_filter.mp hw
    have hw0 := hzero w hwB
    have htwo := r69c_retained_full_two hc hm (SimpleGraph.deleteEdges_adj.mp e).1.symm hv5
    change 2 ≤ neighboursIn H (degreeClass G 7) w at htwo
    have hh := hfull w
    omega

/-- All nonempty omitted shores of size at most six are excluded.
The seven-vertex boundary is the only remaining small-order case. -/
theorem r69c_small_shore_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    {B : Finset V} (hne : B.Nonempty) (hsmall : B.card ≤ 6)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B)) : False := by
  classical
  by_cases h : (B.filter (fun v => G.degree v=7)).card=0
  · apply r69c_no_full_shore_impossible hc hS hmin hm hcover hnear hne hdense
    intro v hv h7
    have hh : v ∈ B.filter (fun v => G.degree v=7) := mem_filter.mpr ⟨hv,h7⟩
    rw [card_eq_zero.mp h] at hh
    simp at hh
  · by_cases h' : (B.filter (fun v => G.degree v=7)).card=1
    · exact r69c_one_full_small_shore_impossible hc hS hmin hm hcover hnear hsmall hdense h'
    · exact r69c_two_full_small_shore_impossible hc hS hmin hm hcover hnear hsmall hdense (by omega)

end Main7A2
#print axioms Main7A2.r69c_full_neighbours_cut_bound
#print axioms Main7A2.r69c_one_full_small_shore_impossible
#print axioms Main7A2.r69c_small_shore_impossible
