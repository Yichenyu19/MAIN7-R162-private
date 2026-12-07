import Main7A2.R71CReserveSixUnique
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r71c_reserve_six_contains_high (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hn : Fintype.card V=13)
    (ha : 3 ≤ (degreeClass G 5).card) {q : V} {B : Finset V}
    (hB : ReserveSixSet G q B) : ∃ v ∈ B, G.degree v=7 := by
  classical
  obtain ⟨hB6,_,hind,hB5⟩ := hB
  by_contra hno
  push Not at hno
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let X := B.filter (fun v => G.degree v=5)
  let Y := B.filter (fun v => G.degree v≠5)
  have hpart := card_filter_add_card_filter_not (s := B) (fun v => G.degree v=5)
  change X.card+Y.card=B.card at hpart
  have hyW : Y ⊆ W := by
    intro v hv
    obtain ⟨hvB,hv5⟩ := mem_filter.mp hv
    have h1 := hmin v
    have h2 := hc.max_degree_le v
    have h3 := hno v hvB
    exact (mem_degreeClass G v 6).2 (by omega)
  have hxA : X ⊆ A := fun v hv => (mem_degreeClass G v 5).2 (mem_filter.mp hv).2
  have hy := card_le_card hyW
  have ho := r57c_min_five_order hc hS hmin
  change 3 ≤ A.card at ha
  change Fintype.card V=2*A.card+2+W.card at ho
  change X.card≤1 at hB5
  have ha3 : A.card=3 := by omega
  have hw5 : W.card=5 := by omega
  have hx1 : X.card=1 := by omega
  have hY : Y=W := eq_of_subset_of_card_le hyW (by omega)
  have hW : W ⊆ B := by rw [← hY]; exact filter_subset _ _
  have hAX := card_sdiff_add_card_eq_card hxA
  have hpoint (v : V) (hv : v ∈ W) : (4:ℤ) ≤ neighboursIn G Q v := by
    have hdeg := (mem_degreeClass G v 6).1 hv
    have hw0 : neighboursIn G W v=0 := by
      rw [r35c_neighboursIn_card]
      have he : W.filter (G.Adj v)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact hind v (hW hv) u (hW (mem_filter.mp hu).1) (mem_filter.mp hu).2
      simp [he]
    have hs : A.filter (G.Adj v) ⊆ A \ X := by
      intro u hu
      exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,fun huX =>
        hind v (hW hv) u (mem_filter.mp huX).1 (mem_filter.mp hu).2⟩
    have hac := card_le_card hs
    have hnA := r35c_neighboursIn_card G A v
    have hp := r57c_min_five_partition hc hmin v
    change neighboursIn G A v+neighboursIn G W v+neighboursIn G Q v=(G.degree v:ℤ) at hp
    omega
  have hI := sum_le_sum (s := W) hpoint
  simp only [sum_const,nsmul_eq_mul] at hI
  change (W.card:ℤ)*4 ≤ edgesBetween G W Q at hI
  have hpointA (v : V) (hv : v ∈ A) : (2:ℤ) ≤ neighboursIn G Q v := by
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hmin v; omega)
    exact full_count_two G hc ((G.mem_neighborFinset v u).1 hu)
  have hJ := sum_le_sum (s := A) hpointA
  simp only [sum_const,nsmul_eq_mul] at hJ
  change (A.card:ℤ)*2 ≤ edgesBetween G A Q at hJ
  have hcap := r57c_full_incidence_capacity hc hmin
  change edgesBetween G A Q+edgesBetween G W Q ≤ 4*(Q.card:ℤ)+(ActualClean G).card at hcap
  obtain ⟨hq,hclean,_⟩ := r51c_min_five_profile G hc hS hmin
  have hFive : FiveVertices G=A := by ext v; simp [A,FiveVertices,degreeClass]
  rw [hFive] at hq
  change Q.card=A.card+2 at hq
  omega

theorem r71c_reserve_high_adjacent (hn : Fintype.card V=13) {q v : V} {B : Finset V}
    (hB : ReserveSixSet G q B) (hv : v ∈ B) (hv7 : G.degree v=7) : G.Adj q v := by
  classical
  obtain ⟨hB6,hq,hind,_⟩ := hB
  let C := univ \ B
  have hcard := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ,hn,hB6] at hcard
  change C.card+6=13 at hcard
  have hs : G.neighborFinset v ⊆ C := by
    intro u hu
    exact mem_sdiff.mpr ⟨mem_univ _,fun huB => hind v hv u huB ((G.mem_neighborFinset v u).1 hu)⟩
  have he : G.neighborFinset v=C := eq_of_subset_of_card_le hs (by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hv7]; omega)
  exact ((G.mem_neighborFinset v q).1 (he.symm ▸ mem_sdiff.mpr ⟨mem_univ _,hq⟩)).symm

/-- A high neighbour can be chosen to intersect every exceptional six-set. -/
theorem r71c_choose_high_neighbour (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hn : Fintype.card V=13)
    (ha : 3 ≤ (degreeClass G 5).card) {q b : V} (hq : G.degree q=7)
    (hthree : neighboursIn G (degreeClass G 7) q=3) (eb : G.Adj q b) (hb : G.degree b=5) :
    ∃ q', G.Adj q q' ∧ G.degree q'=7 ∧ ∀ B, ReserveSixSet G q B → q' ∈ B := by
  classical
  by_cases h : ∃ B, ReserveSixSet G q B
  · obtain ⟨B,hB⟩ := h
    obtain ⟨q',hq'B,hq'⟩ := r71c_reserve_six_contains_high hc hS hmin hn ha hB
    refine ⟨q',r71c_reserve_high_adjacent hn hB hq'B hq',hq',?_⟩
    intro D hD
    rw [← r71c_reserve_six_unique hc hmin hn ha hq hthree eb hb hB hD]
    exact hq'B
  · rw [r35c_neighboursIn_card] at hthree
    obtain ⟨q',hq'⟩ := card_pos.mp (show 0 < ((degreeClass G 7).filter (G.Adj q)).card by omega)
    exact ⟨q',(mem_filter.mp hq').2,(mem_degreeClass G q' 7).1 (mem_filter.mp hq').1,
      fun B hB => False.elim (h ⟨B,hB⟩)⟩

end Main7A2
#print axioms Main7A2.r71c_reserve_six_contains_high
#print axioms Main7A2.r71c_reserve_high_adjacent
#print axioms Main7A2.r71c_choose_high_neighbour
