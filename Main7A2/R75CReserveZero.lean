import Main7A2.R74CReserveMiddle
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.ReserveObstruction
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q q' : V} {ι : Type*} [Fintype ι] (P : ReserveObstruction G q q' ι)

theorem shore_two_eq (hne : q≠q') (hz : P.shore.card=2) :
    P.shore={q,q'} := by
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact P.left_mem
    · rw [mem_singleton] at h
      rw [h]
      exact P.right_mem
  · rw [card_pair hne,hz]

theorem residual_neighbours {v : V} (hv : v ∈ univ \ (P.shore ∪ P.union)) :
    G.neighborFinset v ⊆ univ \ P.union := by
  intro w hw
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hwU
  obtain ⟨i,hi⟩ := P.mem_union_iff.mp hwU
  have e := (G.mem_neighborFinset v w).1 hw
  rcases P.closed i w hi v e.symm with h | h
  · exact (mem_sdiff.mp hv).2 (mem_union_left _ h)
  · exact (mem_sdiff.mp hv).2 (mem_union_right _ (P.block_subset i h))

/-- The s=0 case with no seven-vertex in the odd union. -/
theorem shore_two_no_high_impossible (hc : SevenCritical G)
    (hmin : ∀ v, 5≤G.degree v)
    (hq : G.degree q=7) (hq' : G.degree q'=7) (hne : q≠q')
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5) (hz : P.shore.card=2)
    (hno : ∀ v ∈ P.union, G.degree v≠7) : False := by
  classical
  let A := P.union.filter (fun v => G.degree v=5)
  let W := P.union.filter (fun v => G.degree v≠5)
  have hz' := P.shore_two_eq hne hz
  have hc1 := P.count
  have hU := P.blocks_lower 5 (P.block_min_five hmin (by omega) hb)
  have ha := P.five_union_cap hb
  change A.card≤1 at ha
  have hpart := card_filter_add_card_filter_not (s := P.union) (fun v => G.degree v=5)
  change A.card+W.card=P.union.card at hpart
  have hW6 (v : V) (hv : v ∈ W) : G.degree v=6 := by
    obtain ⟨hvU,hv5⟩ := mem_filter.mp hv
    have h1 := hmin v
    have h2 := hc.max_degree_le v
    have h3 := hno v hvU
    omega
  have hsub : W ⊆ (degreeClass G 6).filter (G.Adj q) := by
    intro v hv
    have hv6 := hW6 v hv
    obtain ⟨i,hi⟩ := P.mem_union_iff.mp (mem_filter.mp hv).1
    have hF : fullNeighbours G v ⊆ P.shore := by
      intro w hw
      obtain ⟨e,hw7⟩ := (mem_fullNeighbours G v w).1 hw
      rcases P.closed i v hi w e with h | h
      · exact h
      · exact False.elim (hno w (P.block_subset i h) hw7)
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv6]; omega)
    have hh := full_count_two G hc ((G.mem_neighborFinset v w).1 hw)
    rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter] at hh
    have he : fullNeighbours G v=P.shore := eq_of_subset_of_card_le hF (by omega)
    have eqv := ((mem_fullNeighbours G v q).1 (he.symm ▸ P.left_mem)).1
    exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,eqv.symm⟩
  have hcard := card_le_card hsub
  obtain ⟨b,eb,hb5⟩ := hb
  have hcap := r71c_high_six_cap hc hmin hq hthree eb hb5
  rw [r35c_neighboursIn_card] at hcap
  omega

/-- The s=0 case with a seven-vertex in the odd union. The residual
five owners would require the same two private full neighbours. -/
theorem shore_two_high_impossible (hc : SevenCritical G)
    (hmin : ∀ v, 5≤G.degree v) (hn : Fintype.card V≤13)
    (ha : 2≤(degreeClass G 5).card)
    (ha2 : (degreeClass G 5).card=2 → Fintype.card V=9)
    (hq : G.degree q=7) (hq' : G.degree q'=7) (hne : q≠q')
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5) (hz : P.shore.card=2)
    (hyes : ∃ v ∈ P.union, G.degree v=7) : False := by
  classical
  let C := univ \ (P.shore ∪ P.union)
  let A := degreeClass G 5
  have hz' := P.shore_two_eq hne hz
  obtain ⟨v,hv,hv7⟩ := hyes
  obtain ⟨i,hi⟩ := P.mem_union_iff.mp hv
  have hd := P.degree_bound hi
  obtain ⟨k,hk⟩ := P.odd i
  have hsub := card_le_card (P.block_subset i)
  have hU7 : 7≤P.union.card := by omega
  have hcard := card_sdiff_add_card_eq_card (subset_univ (P.shore ∪ P.union))
  rw [card_union_of_disjoint P.union_disjoint.symm,card_univ] at hcard
  change C.card+(P.shore.card+P.union.card)=Fintype.card V at hcard
  have hC4 : C.card≤4 := by omega
  have hCno (w : V) (hw : w ∈ C) : G.degree w≠7 := by
    have hh := card_le_card (P.residual_neighbours hw)
    rw [SimpleGraph.card_neighborFinset_eq_degree,card_sdiff_of_subset (subset_univ P.union),card_univ] at hh
    have hhi := hc.max_degree_le w
    omega
  obtain ⟨b,eb,hb5⟩ := hb
  have hbA : b ∈ A := (mem_degreeClass G b 5).2 hb5
  have hAres : A.erase b ⊆ C := by
    intro w hw
    obtain ⟨hwb,hwA⟩ := mem_erase.mp hw
    have hw5 := (mem_degreeClass G w 5).1 hwA
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    intro h
    rcases mem_union.mp h with hwZ | hwU
    · rw [hz'] at hwZ
      simp only [mem_insert,mem_singleton] at hwZ
      rcases hwZ with h | h
      · rw [h,hq] at hw5; omega
      · rw [h,hq'] at hw5; omega
    · obtain ⟨j,hj⟩ := P.mem_union_iff.mp hwU
      exact P.no_reserve j w hj ⟨hw5,b,hb5,eb,hwb.symm⟩
  have hAcard := card_le_card hAres
  rw [card_erase_of_mem hbA] at hAcard
  change 2≤A.card at ha
  have ha3 : 3≤A.card := by
    by_contra h
    have he : A.card=2 := by omega
    have hn9 := ha2 he
    omega
  have hfull (w : V) (hw : w ∈ A.erase b) :
      fullNeighbours G w=P.shore := by
    have hwC := hAres hw
    have hw5 := (mem_degreeClass G w 5).1 (mem_erase.mp hw).2
    have hs : fullNeighbours G w ⊆ P.shore := by
      intro z hzF
      obtain ⟨e,hz7⟩ := (mem_fullNeighbours G w z).1 hzF
      have hnU := (mem_sdiff.mp (P.residual_neighbours hwC ((G.mem_neighborFinset w z).2 e))).2
      by_contra hnZ
      exact hCno z (mem_sdiff.mpr ⟨mem_univ _,fun h => by
        rcases mem_union.mp h with h | h
        · exact hnZ h
        · exact hnU h⟩) hz7
    have hh := five_full_count_ge_two_R41 hc hw5
    exact eq_of_subset_of_card_le hs (by omega)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (A.erase b).card by rw [card_erase_of_mem hbA]; omega)
  obtain ⟨y,hy,hyx⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < (A.erase b).card by
      rw [card_singleton,card_erase_of_mem hbA]; omega)
  have hxy : x≠y := fun h => hyx (by simp [h])
  have hx5 := (mem_degreeClass G x 5).1 (mem_erase.mp hx).2
  have hy5 := (mem_degreeClass G y 5).1 (mem_erase.mp hy).2
  have hxF := hfull x hx
  have hyF := hfull y hy
  have hp := five_two_full_all_private hc hx5 (by rw [hxF,hz]) (fun z _ h => by have := hmin z; omega)
  have hqF : q ∈ fullNeighbours G x := hxF.symm ▸ P.left_mem
  have hqFy : q ∈ fullNeighbours G y := hyF.symm ▸ P.left_mem
  have hL := hp q hqF
  have hyL := (mem_lowHits G q y).2 ⟨((mem_fullNeighbours G y q).1 hqFy).1.symm,by omega⟩
  rw [hL,mem_singleton] at hyL
  exact hxy hyL.symm

theorem shore_two_impossible (hc : SevenCritical G)
    (hmin : ∀ v, 5≤G.degree v) (hn : Fintype.card V≤13)
    (ha : 2≤(degreeClass G 5).card)
    (ha2 : (degreeClass G 5).card=2 → Fintype.card V=9)
    (hq : G.degree q=7) (hq' : G.degree q'=7) (hne : q≠q')
    (hthree : neighboursIn G (degreeClass G 7) q=3)
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5) (hz : P.shore.card=2) : False := by
  by_cases h : ∃ v ∈ P.union, G.degree v=7
  · exact P.shore_two_high_impossible hc hmin hn ha ha2 hq hq' hne hb hz h
  · push Not at h
    exact P.shore_two_no_high_impossible hc hmin hq hq' hne hthree hb hz h

end Main7A2.ReserveObstruction
#print axioms Main7A2.ReserveObstruction.shore_two_no_high_impossible
#print axioms Main7A2.ReserveObstruction.shore_two_high_impossible
#print axioms Main7A2.ReserveObstruction.shore_two_impossible
