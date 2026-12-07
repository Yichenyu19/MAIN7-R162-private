import Main7A2.R66CLastSixProfile
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two five owners whose full stars cover the full class
cannot share a six. The R87 capacity applies in both directions. -/
theorem r66c_covering_owners_no_shared_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x=5) (hy : G.degree y=5) (hxy : x ≠ y)
    (hs : G.degree s=6) (ex : G.Adj s x) (ey : G.Adj s y)
    (hcover : degreeClass G 7 ⊆ fullNeighbours G x ∪ fullNeighbours G y) : False := by
  classical
  let F := fullNeighbours G s
  have hX := r87_shared_six_common_full_bound hc hS ey ex hs hy hx hxy
  have hY := r87_shared_six_common_full_bound hc hS ex ey hs hx hy hxy.symm
  change (F.filter (G.Adj x)).card ≤ 1 at hX
  change (F.filter (G.Adj y)).card ≤ 1 at hY
  have hsub : F ⊆ F.filter (G.Adj x) ∪ F.filter (G.Adj y) := by
    intro w hw
    have hwQ := (mem_degreeClass G w 7).2 ((mem_fullNeighbours G s w).1 hw).2
    rcases mem_union.mp (hcover hwQ) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,((mem_fullNeighbours G x w).1 h).1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,((mem_fullNeighbours G y w).1 h).1⟩)
  have hh := card_le_card hsub
  have hu := card_union_le (F.filter (G.Adj x)) (F.filter (G.Adj y))
  have hF := full_count_val G hc ex
  rw [hx,r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter] at hF
  change 8 ≤ (5:ℤ)+(F.card:ℤ) at hF
  omega

/-- Eliminate the final fifteen-vertex adjacent residue by the
shared-six capacity, without needing the general E.1 theorem. -/
theorem r66c_adjacent_last_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card=5) (hd : (PairedFive G).card=2)
    (hw : (degreeClass G 6).card=3) (hz : (ActualClean G).card=0)
    {x y : V} (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) : False := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let O := A \ PairedFive G
  let B := fullNeighbours G y
  let T := Q \ B
  obtain ⟨hD,hEq,_,hO,_,_,_⟩ := r65c_five_owner_support_pool hc hS hmin hgood ha hd e hx hy
  have hlong := r65c_five_owner_all_long hc hS hmin hgood ha hd (by omega) e hx hy
  have hone := r66c_last_owner_one_six hc hS hmin hgood ha hd (by omega) e hx hy
  have hthree := r66c_last_six_three_full hc hS hmin hgood ha hd hw hz e hx hy
  have hsingle (v : V) (hv : v ∈ A) : ∃ s ∈ W, W.filter (G.Adj v) = {s} := by
    have hh := hone v hv
    rw [r35c_neighboursIn_card] at hh
    change ((W.filter (G.Adj v)).card:ℤ)=1 at hh
    obtain ⟨s,hs⟩ := card_eq_one.mp (by exact_mod_cast hh : (W.filter (G.Adj v)).card=1)
    have hm : s ∈ W.filter (G.Adj v) := by rw [hs]; simp
    exact ⟨s,(mem_filter.mp hm).1,hs⟩
  obtain ⟨s,hs,hxs⟩ := hsingle x ((mem_degreeClass G x 5).2 hx)
  obtain ⟨t,ht,hyt⟩ := hsingle y ((mem_degreeClass G y 5).2 hy)
  have exs : G.Adj x s := (mem_filter.mp (show s ∈ W.filter (G.Adj x) by rw [hxs]; simp)).2
  have eyt : G.Adj y t := (mem_filter.mp (show t ∈ W.filter (G.Adj y) by rw [hyt]; simp)).2
  have hs6 := (mem_degreeClass G s 6).1 hs
  have ht6 := (mem_degreeClass G t 6).1 ht
  have hst : s ≠ t := by
    intro h
    subst t
    have h4 := (show FiveFiveRoot G x y from ⟨e,hx,hy⟩).common_six_four_full hc hs6 exs eyt
    have h3 := hthree s hs
    omega
  have hcover : Q ⊆ B ∪ T := by
    intro v hv
    by_cases h : v ∈ B
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩)
  have hno (v : V) (hv : v ∈ O) : ¬ G.Adj v s ∧ ¬ G.Adj v t := by
    have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
    have hvN := (mem_sdiff.mp hv).2
    have hxv : x ≠ v := by
      intro h
      exact hvN (by rw [← h,hD]; simp)
    have hyv : y ≠ v := by
      intro h
      exact hvN (by rw [← h,hD]; simp)
    have hvF : fullNeighbours G v=T := hlong v hv
    constructor
    · intro ev
      apply r66c_covering_owners_no_shared_six hc hS hx hv5 hxv hs6 exs.symm ev.symm
      rw [hEq,hvF]
      exact hcover
    · intro ev
      apply r66c_covering_owners_no_shared_six hc hS hy hv5 hyv ht6 eyt.symm ev.symm
      rw [hvF]
      exact hcover
  have hstW : ({s,t}:Finset V) ⊆ W := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hs
    · rwa [mem_singleton.mp hv]
  have hcard : (W \ {s,t}).card=1 := by
    rw [card_sdiff_of_subset hstW,hw,card_pair hst]
  obtain ⟨u,hu⟩ := card_eq_one.mp hcard
  have huW : u ∈ W := (mem_sdiff.mp (show u ∈ W \ {s,t} by rw [hu]; simp)).1
  have hOu : O ⊆ A.filter (G.Adj u) := by
    intro v hv
    obtain ⟨r,hr,hvr⟩ := hsingle v (mem_sdiff.mp hv).1
    have evr : G.Adj v r := (mem_filter.mp (show r ∈ W.filter (G.Adj v) by rw [hvr]; simp)).2
    have hrst : r ∉ ({s,t}:Finset V) := by
      intro hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact (hno v hv).1 evr
      · exact (hno v hv).2 evr
    have hrU : r ∈ W \ {s,t} := mem_sdiff.mpr ⟨hr,hrst⟩
    rw [hu,mem_singleton] at hrU
    exact mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hrU ▸ evr.symm⟩
  have hload := r63c_min_five_six_load hc hS hmin hgood u ((mem_degreeClass G u 6).1 huW)
  rw [r35c_neighboursIn_card] at hload
  have hh := card_le_card hOu
  change O.card=3 at hO
  change ((A.filter (G.Adj u)).card:ℤ) ≤ 2 at hload
  omega

theorem r66c_adjacent_order_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) {x y : V}
    (e : G.Adj x y) (hx : G.degree x=5) (hy : G.degree y=5) :
    Fintype.card V ≤ 14 := by
  rcases r65c_adjacent_order_le_fifteen hc hS hmin hgood e hx hy with h | ⟨_,ha,hd,hw,hz⟩
  · exact h
  · exact False.elim (r66c_adjacent_last_impossible hc hS hmin hgood ha hd hw hz e hx hy)

theorem r66c_min_five_dichotomy (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) :
    Fintype.card V ≤ 14 ∨
      ((degreeClass G 6).card=0 ∧ ∀ x y, G.degree x=5 → G.degree y=5 → ¬ G.Adj x y) := by
  classical
  by_cases hind : ∀ x y, G.degree x=5 → G.degree y=5 → ¬ G.Adj x y
  · rcases r62c_independent_min_five_dichotomy hc hS hmin hind with h | h
    · exact .inl h
    · exact .inr ⟨h,hind⟩
  push_neg at hind
  obtain ⟨x,y,hx,hy,e⟩ := hind
  exact .inl (r66c_adjacent_order_bound hc hS hmin hgood e hx hy)

theorem r66c_min_five_odd_order_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) (hodd : ¬ Even (Fintype.card V)) :
    Fintype.card V ≤ 13 := by
  rcases r66c_min_five_dichotomy hc hS hmin hgood with h | ⟨_,hind⟩
  · by_contra hn
    have he : Fintype.card V=14 := by omega
    exact hodd (by rw [he]; decide)
  · exact r62c_independent_odd_order_bound hc hS hmin hind hodd

end Main7A2
#print axioms Main7A2.r66c_covering_owners_no_shared_six
#print axioms Main7A2.r66c_adjacent_last_impossible
#print axioms Main7A2.r66c_adjacent_order_bound
#print axioms Main7A2.r66c_min_five_dichotomy
#print axioms Main7A2.r66c_min_five_odd_order_bound
