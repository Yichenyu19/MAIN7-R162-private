import Main7A2.R70CSevenShoreOne
import Main7A2.AuditR93SharedMarkActual
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {M : G.Subgraph} [DecidableRel (G.deleteEdges M.edgeSet).Adj]

theorem r70c_seven_shore_multiple_full (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hm : M.IsPerfectMatching) {B : Finset V} (hB : B.card=7)
    (hdense : 3 ≤ inducedExcess (G.deleteEdges M.edgeSet) 5 (univ \ B))
    (hq : 2 ≤ (B.filter (fun v => G.degree v=7)).card) : False := by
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
  have hcU := card_le_card (union_subset hTB hQB)
  rw [card_union_of_disjoint hdis,hB] at hcU
  have hb := r69c_dense_shore_budget hc hS hmin hm.1 (fun v _ => hcover v) B hdense
  change (Q.card:ℤ)+edgesBetween H B C+1 ≤ (T.card:ℤ)+_ at hb
  rw [hu] at hb
  norm_num at hb
  change 2 ≤ Q.card at hq
  have hn := r77_edges_nonneg (G := H) B C
  have htpos : 0 < T.card := by omega
  have hqmax : Q.card ≤ 3 := by omega
  have hdegQ (v : V) (hv : v ∈ Q) : H.degree v=6 := by
    have h := degree_deletePerfectMatching hm v
    have h7 := (mem_filter.mp hv).2
    change H.degree v+1=G.degree v at h
    omega
  have hdegT (v : V) (hv : v ∈ T) : H.degree v=4 := by
    have h := degree_deletePerfectMatching hm v
    have h5 := (mem_filter.mp hv).2.1
    change H.degree v+1=G.degree v at h
    omega
  have hcut (v : V) (hv : v ∈ B) : neighboursIn H C v ≤ edgesBetween H B C :=
    single_le_sum (fun u _ => SixSupport.nin_nonneg H C u) hv
  have hsum (v : V) : neighboursIn H C v+neighboursIn H B v=(H.degree v:ℤ) := by
    have h := neighboursIn_sdiff_add H (subset_univ B) v
    rwa [neighboursIn_univ] at h
  have hUnion (hc : T.card+Q.card=7) : T ∪ Q=B := by
    apply eq_of_subset_of_card_le (union_subset hTB hQB)
    rw [card_union_of_disjoint hdis,hB,hc]
  by_cases hq2 : Q.card=2
  · have hp (v : V) (hv : v ∈ Q) : (1:ℤ) ≤ neighboursIn H C v := by
      by_contra hn
      have hz : neighboursIn H C v=0 := by have := SixSupport.nin_nonneg H C v; omega
      obtain ⟨w,hw⟩ := card_pos.mp htpos
      have hne : w ≠ v := fun h => disjoint_left.mp hdis hw (h.symm ▸ hv)
      have e := r70c_closed_six_universal hB (hQB hv) (hdegQ v hv) hz w (hTB hw) hne
      have hh := r69c_retained_full_two hc hm.1 (SimpleGraph.deleteEdges_adj.mp e).1 (mem_filter.mp hw).2.1
      change 2 ≤ neighboursIn H (degreeClass G 7) v at hh
      have hbound := r70c_full_row_cut_bound (M := M) B hv
      change neighboursIn H (degreeClass G 7) v+1 ≤ (Q.card:ℤ)+neighboursIn H C v at hbound
      omega
    have hs := sum_le_sum (s := Q) hp
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change (Q.card:ℤ) ≤ edgesBetween H Q C at hs
    have hmono := SixSupport.edges_mono H hQB (subset_refl C)
    have ht5 : T.card=5 := by omega
    have he := hUnion (by omega)
    have hsplit : edgesBetween H B C=edgesBetween H T C+edgesBetween H Q C := by
      rw [← he]
      unfold edgesBetween
      exact sum_union hdis
    obtain ⟨v,hv⟩ := card_pos.mp htpos
    have hcap := r69c_retained_five_cap (M := M) hc hS hmin (T := T)
      (fun w hw => (mem_filter.mp hw).2.1) (mem_filter.mp hv).2.1
    change neighboursIn H T v ≤ 1 at hcap
    have hqcap := r77_nin_le_card (G := H) Q v
    have hrow := neighboursIn_disjoint_union H hdis v
    rw [he] at hrow
    have hdeg := hdegT v hv
    have hsumv := hsum v
    have hvcut : neighboursIn H C v ≤ edgesBetween H T C :=
      single_le_sum (fun u _ => SixSupport.nin_nonneg H C u) hv
    omega
  · have hq3 : Q.card=3 := by omega
    have ht4 : T.card=4 := by omega
    have hc0 : edgesBetween H B C=0 := by omega
    have he := hUnion (by omega)
    have hz (v : V) (hv : v ∈ B) : neighboursIn H C v=0 := by
      have h := hcut v hv
      have h' := SixSupport.nin_nonneg H C v
      omega
    have huniv (q : V) (hq : q ∈ Q) (v : V) (hv : v ∈ T) : H.Adj q v := by
      have hne : v ≠ q := fun h => disjoint_left.mp hdis hv (h.symm ▸ hq)
      exact r70c_closed_six_universal hB (hQB hq) (hdegQ q hq) (hz q (hQB hq)) v (hTB hv) hne
    obtain ⟨y,hy⟩ := card_pos.mp htpos
    have hy5 := (mem_filter.mp hy).2.1
    have hrow := neighboursIn_disjoint_union H hdis y
    rw [he] at hrow
    have hcap := r77_nin_le_card (G := H) Q y
    have hdy := hdegT y hy
    have hsy := hsum y
    have hzy := hz y (hTB hy)
    have hpos : 0 < neighboursIn H T y := by omega
    rw [r35c_neighboursIn_card] at hpos
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.filter (H.Adj y)).card by omega)
    obtain ⟨hxT,eyx⟩ := mem_filter.mp hx
    have hx5 := (mem_filter.mp hxT).2.1
    have exy : G.Adj x y := (SimpleGraph.deleteEdges_adj.mp eyx).1.symm
    let L := GoodPairSlots G x y
    have hl := r68c_nearGoodFiveFive_proved hc x y exy hx5 hy5
    change 3 ≤ L.card at hl
    have hLG : L.filter (G.Adj y)=L := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      apply card_le_card
      intro w hw
      exact mem_filter.mpr ⟨hw,((mem_fullNeighbours G y w).1 (mem_filter.mp hw).1).1⟩
    have hLH : L.filter (H.Adj y)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwL,ew⟩ := mem_filter.mp hw
      have hw7 := ((mem_fullNeighbours G y w).1 (mem_filter.mp hwL).1).2
      have hwB : w ∈ B := by
        by_contra h
        have hn : w ∈ C.filter (H.Adj y) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,ew⟩
        have hp := card_pos.mpr (show (C.filter (H.Adj y)).Nonempty from ⟨w,hn⟩)
        rw [r35c_neighboursIn_card] at hzy
        omega
      have hwQ : w ∈ Q := mem_filter.mpr ⟨hwB,hw7⟩
      have hsub : T ⊆ lowHits G w := by
        intro v hv
        have e := (SimpleGraph.deleteEdges_adj.mp (huniv w hwQ v hv)).1
        have hv5 := (mem_filter.mp hv).2.1
        exact (mem_lowHits G w v).2 ⟨e,by omega⟩
      have hh := card_le_card (hsub.trans (mem_filter.mp hwL).2)
      have hc2 : ({x,y}:Finset V).card ≤ 2 := by rw [card_pair exy.ne]
      omega
    have hr := r69c_matching_retained hm.1 L y
    rw [r35c_neighboursIn_card,r35c_neighboursIn_card] at hr
    change ((L.filter (G.Adj y)).card:ℤ)-1 ≤ ((L.filter (H.Adj y)).card:ℤ) at hr
    rw [hLG,hLH,card_empty] at hr
    omega

end Main7A2
#print axioms Main7A2.r70c_seven_shore_multiple_full
