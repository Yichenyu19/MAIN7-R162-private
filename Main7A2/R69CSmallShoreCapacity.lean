import Main7A2.R69CMatchingShore
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

theorem r69c_retained_full_one (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (v : V) :
    1 ≤ neighboursIn (G.deleteEdges M.edgeSet) (degreeClass G 7) v := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin v; omega)
  have h := full_count_two G hc ((G.mem_neighborFinset v w).1 hw)
  have hh := r69c_matching_retained hm (degreeClass G 7) v
  omega

theorem r69c_retained_full_two (hc : SevenCritical G) (hm : M.IsMatching)
    {v w : V} (e : G.Adj v w) (hw : G.degree w=5) :
    2 ≤ neighboursIn (G.deleteEdges M.edgeSet) (degreeClass G 7) v := by
  have h := full_count_val G hc e
  rw [hw] at h
  have hh := r69c_matching_retained hm (degreeClass G 7) v
  omega

/-- The induced five graph is a matching, and deletion cannot add an edge. -/
theorem r69c_retained_five_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) {T : Finset V}
    (hT : ∀ w ∈ T, G.degree w=5) {v : V} (hv : G.degree v=5) :
    neighboursIn (G.deleteEdges M.edgeSet) T v ≤ 1 := by
  classical
  rw [r35c_neighboursIn_card]
  have h : ((T.filter ((G.deleteEdges M.edgeSet).Adj v)).card) ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    exact r68c_five_induced_matching hc hS hmin (hT x hx) hv (hT y hy)
      (SimpleGraph.deleteEdges_adj.mp ex).1 (SimpleGraph.deleteEdges_adj.mp ey).1
  exact_mod_cast h

/-- Any nonempty omitted shore with no original full vertex has
strictly positive cut payment, independently of its order. -/
theorem r69c_no_full_shore_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    {B : Finset V} (hne : B.Nonempty)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B))
    (hno : ∀ v ∈ B, G.degree v ≠ 7) : False := by
  classical
  let H := G.deleteEdges M.edgeSet
  let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
  let Q := B.filter (fun v => G.degree v=7)
  let C := univ \ B
  have hQ : Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hno v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hB := r69c_dense_shore_budget hc hS hmin hm hcover B hdense
  change (Q.card:ℤ) + edgesBetween H B C + 1 ≤ (T.card:ℤ) + _ at hB
  rw [hQ,card_empty,Nat.cast_zero,zero_add] at hB
  have hsub : degreeClass G 7 ⊆ C := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => hno v h ((mem_degreeClass G v 7).1 hv)⟩
  have hp (v : V) (hv : v ∈ B) : (1:ℤ) ≤ neighboursIn H C v :=
    (r69c_retained_full_one hc hmin hm v).trans (SixSupport.nin_mono H hsub v)
  have hsum := sum_le_sum (s := B) hp
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
  change (B.card:ℤ) ≤ edgesBetween H B C at hsum
  have hTB : T ⊆ B := filter_subset _ _
  have ht := card_le_card hTB
  have he : T=B := eq_of_subset_of_card_le hTB (by omega)
  have hfive (v : V) (hv : v ∈ B) : G.degree v=5 :=
    (mem_filter.mp (he.symm ▸ hv)).2.1
  have hmatched (v : V) (hv : v ∈ B) : v ∈ M.verts :=
    (mem_filter.mp (he.symm ▸ hv)).2.2
  have hp' (v : V) (hv : v ∈ B) : (3:ℤ) ≤ neighboursIn H C v := by
    have h1 := r69c_matching_degree hm v
    rw [if_pos (hmatched v hv),hfive v hv] at h1
    change H.degree v+1=5 at h1
    have h2 := r69c_retained_five_cap (M := M) hc hS hmin hfive (hfive v hv)
    change neighboursIn H B v ≤ 1 at h2
    have h3 := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ] at h3
    change neighboursIn H C v+neighboursIn H B v=(H.degree v:ℤ) at h3
    omega
  have hsum' := sum_le_sum (s := B) hp'
  simp only [sum_const,nsmul_eq_mul] at hsum'
  change (B.card:ℤ)*3 ≤ edgesBetween H B C at hsum'
  have hpos := card_pos.mpr hne
  omega

/-- Exact full-vertex cut lower bound on any omitted shore of size at most seven. -/
theorem r69c_shore_full_cut (hm : M.IsMatching)
    (hcover : ∀ v, G.degree v=7 → v ∈ M.verts) (B : Finset V) :
    let Q := B.filter (fun v => G.degree v=7)
    (Q.card:ℤ)*(7-(B.card:ℤ)) ≤
      edgesBetween (G.deleteEdges M.edgeSet) Q (univ \ B) := by
  classical
  dsimp only
  let H := G.deleteEdges M.edgeSet
  let Q := B.filter (fun v => G.degree v=7)
  have hp (v : V) (hv : v ∈ Q) : 7-(B.card:ℤ) ≤ neighboursIn H (univ \ B) v := by
    obtain ⟨hvB,hv7⟩ := mem_filter.mp hv
    have hd := r69c_matching_degree hm v
    rw [if_pos (hcover v hv7),hv7] at hd
    change H.degree v+1=7 at hd
    have hn := r77_nin_self_le (G := H) B hvB
    have hs := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ] at hs
    omega
  unfold edgesBetween
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := Q) hp

/-- If at least two original full vertices are omitted, the
five-matching restriction rules out every shore of size <=6. -/
theorem r69c_two_full_small_shore_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsMatching) (hcover : ∀ v, G.degree v=7 → v ∈ M.verts)
    (hnear : (univ.filter (fun v : V => v ∉ M.verts)).card ≤ 1)
    {B : Finset V} (hsmall : B.card ≤ 6)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B))
    (hq : 2 ≤ (B.filter (fun v => G.degree v=7)).card) : False := by
  classical
  let H := G.deleteEdges M.edgeSet
  let T := B.filter (fun v => G.degree v=5 ∧ v ∈ M.verts)
  let Q := B.filter (fun v => G.degree v=7)
  let C := univ \ B
  have hTB : T ⊆ B := filter_subset _ _
  have hQB : Q ⊆ B := filter_subset _ _
  have hdis : Disjoint T Q := by
    apply disjoint_left.mpr
    intro v hv hw
    have h5 := (mem_filter.mp hv).2.1
    have h7 := (mem_filter.mp hw).2
    omega
  have hUnion := card_le_card (union_subset hTB hQB)
  rw [card_union_of_disjoint hdis] at hUnion
  have hb := r69c_dense_shore_budget hc hS hmin hm hcover B hdense
  change (Q.card:ℤ)+edgesBetween H B C+1 ≤ (T.card:ℤ)+_ at hb
  have hf := r69c_shore_full_cut hm hcover B
  change (Q.card:ℤ)*(7-(B.card:ℤ)) ≤ edgesBetween H Q C at hf
  have hmono := SixSupport.edges_mono H hQB (subset_refl C)
  change 2 ≤ Q.card at hq
  have hmul : (Q.card:ℤ) ≤ (Q.card:ℤ)*(7-(B.card:ℤ)) := by
    have ht : (1:ℤ) ≤ 7-(B.card:ℤ) := by omega
    simpa using mul_le_mul_of_nonneg_left ht (show (0:ℤ) ≤ Q.card by positivity)
  have ht4 : 4 ≤ T.card := by omega
  have hRest := card_sdiff_add_card_eq_card hTB
  have hrow (v : V) (hv : v ∈ T) : (1:ℤ) ≤ neighboursIn H C v := by
    obtain ⟨hvB,hv5,hvm⟩ := mem_filter.mp hv
    have hd := r69c_matching_degree hm v
    rw [if_pos hvm,hv5] at hd
    change H.degree v+1=5 at hd
    have hf := r69c_retained_five_cap (M := M) hc hS hmin (T := T)
      (fun w hw => (mem_filter.mp hw).2.1) hv5
    change neighboursIn H T v ≤ 1 at hf
    have hr := r77_nin_le_card (G := H) (B \ T) v
    have hs := neighboursIn_sdiff_add H hTB v
    have hs' := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ] at hs'
    change neighboursIn H C v+neighboursIn H B v=(H.degree v:ℤ) at hs'
    omega
  have ht := sum_le_sum (s := T) hrow
  simp only [sum_const,nsmul_eq_mul,mul_one] at ht
  change (T.card:ℤ) ≤ edgesBetween H T C at ht
  have hsum : edgesBetween H (T ∪ Q) C = edgesBetween H T C + edgesBetween H Q C := by
    unfold edgesBetween
    exact sum_union hdis
  have hmono' := SixSupport.edges_mono H (union_subset hTB hQB) (subset_refl C)
  rw [hsum] at hmono'
  omega

end Main7A2
#print axioms Main7A2.r69c_retained_full_one
#print axioms Main7A2.r69c_retained_full_two
#print axioms Main7A2.r69c_retained_five_cap
#print axioms Main7A2.r69c_no_full_shore_impossible
#print axioms Main7A2.r69c_shore_full_cut
#print axioms Main7A2.r69c_two_full_small_shore_impossible
