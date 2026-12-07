import Main7A2.R74CReserveMiddle
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.ReserveObstruction
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {q q' : V} {ι : Type*} [Fintype ι] (P : ReserveObstruction G q q' ι)

theorem singleton_neighbours {v : V} (hv : v ∈ P.singletonUnion) :
    G.neighborFinset v ⊆ P.shore := by
  obtain ⟨i,hi,hc⟩ := P.singleton_mem hv
  intro w hw
  have e := (G.mem_neighborFinset v w).1 hw
  rcases P.closed i v hi w e with h | h
  · exact h
  · exact False.elim (e.ne (card_le_one.mp (show (P.blocks i).card≤1 by omega) v hi w h))

theorem singleton_six_universal (hz : P.shore.card=6)
    {v : V} (hv : v ∈ P.singletonUnion) (hv6 : G.degree v=6) :
    ∀ w ∈ P.shore, G.Adj v w := by
  have he := eq_of_subset_of_card_le (P.singleton_neighbours hv) (by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hz,hv6])
  intro w hw
  exact (G.mem_neighborFinset v w).1 (he.symm ▸ hw)

/-- The s=4 branch. Three six-singletons force all remaining five
owners to have two private full supports. All five support sets
are then disjoint, impossible for a>=3 and |Q|=a+2. -/
theorem shore_six_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (hmin : ∀ v, 5≤G.degree v) (hn : Fintype.card V≤13)
    (ha : 2≤(degreeClass G 5).card)
    (ha2 : (degreeClass G 5).card=2 → Fintype.card V=9)
    (hq : G.degree q=7) (hthree : neighboursIn G (degreeClass G 7) q=3)
    (hb : ∃ b, G.Adj q b ∧ G.degree b=5) (hz : P.shore.card=6) : False := by
  classical
  let L := P.singletonUnion
  let X := L.filter (fun v => G.degree v=5)
  let Y := L.filter (fun v => G.degree v≠5)
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  have hLsub : L ⊆ P.union := by
    intro v hv
    obtain ⟨i,hi,_⟩ := P.singleton_mem hv
    exact P.block_subset i hi
  have hX := (card_le_card (filter_subset_filter _ hLsub)).trans (P.five_union_cap hb)
  change X.card≤1 at hX
  have hpart := card_filter_add_card_filter_not (s := L) (fun v => G.degree v=5)
  change X.card+Y.card=L.card at hpart
  have hy6 (v : V) (hv : v ∈ Y) : G.degree v=6 := by
    obtain ⟨hvL,hv5⟩ := mem_filter.mp hv
    have hh := card_le_card (P.singleton_neighbours hvL)
    rw [SimpleGraph.card_neighborFinset_eq_degree,hz] at hh
    have hm := hmin v
    omega
  have hYq : Y ⊆ W.filter (G.Adj q) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 (hy6 v hv),
      (P.singleton_six_universal hz (mem_filter.mp hv).1 (hy6 v hv) q P.left_mem).symm⟩
  obtain ⟨b,eb,hb5⟩ := hb
  have hcap := r71c_high_six_cap hc hmin hq hthree eb hb5
  rw [r35c_neighboursIn_card] at hcap
  change (((W.filter (G.Adj q)).card:ℤ))≤3 at hcap
  have hY := card_le_card hYq
  have hB := P.singleton_budget
  have hC := P.count
  have ht := P.total_bound
  have hL := P.singleton_card
  change L.card=P.singletonIndices.card at hL
  have hL4 : L.card=4 := by omega
  have hY3 : Y.card=3 := by omega
  have hU7 : P.union.card=7 := by omega
  have hn13 : Fintype.card V=13 := by omega
  have hcover := P.full_cover (by omega)
  have ha3 : 3≤A.card := by
    by_contra hn
    have ha' : (degreeClass G 5).card=2 := by change ¬ 3≤(degreeClass G 5).card at hn; omega
    have := ha2 ha'
    omega
  have hprivate (v : V) (hv : v ∈ A) (hvZ : v ∈ P.shore) :
      ∀ w ∈ fullNeighbours G v, lowHits G w={v} := by
    have hsub : Y ⊆ W.filter (G.Adj v) := by
      intro u hu
      exact mem_filter.mpr ⟨(mem_degreeClass G u 6).2 (hy6 u hu),
        (P.singleton_six_universal hz (mem_filter.mp hu).1 (hy6 u hu) v hvZ).symm⟩
    have hh := card_le_card hsub
    have hW : 3≤neighboursIn G W v := by rw [r35c_neighboursIn_card]; omega
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hp := r57c_min_five_partition hc hmin v
    change neighboursIn G A v+neighboursIn G W v+neighboursIn G Q v=(G.degree v:ℤ) at hp
    have hf := five_full_count_ge_two_R41 hc hv5
    have hF : neighboursIn G Q v=((fullNeighbours G v).card:ℤ) := by
      rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
    have hnn := SixSupport.nin_nonneg G A v
    have hf2 : (fullNeighbours G v).card=2 := by omega
    exact five_two_full_all_private hc hv5 hf2 (fun w _ h => by have := hmin w; omega)
  have hdis : (↑A : Set V).PairwiseDisjoint (fullNeighbours G) := by
    intro v hv w hw hne
    change v ∈ A at hv
    change w ∈ A at hw
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hw5 := (mem_degreeClass G w 5).1 hw
    have hsome : v ∈ P.shore ∨ w ∈ P.shore := by
      by_contra hn
      push Not at hn
      have hvU : v ∈ P.union := by
        have h : v ∈ P.shore ∪ P.union := by rw [hcover]; exact mem_univ _
        exact (mem_union.mp h).resolve_left hn.1
      have hwU : w ∈ P.union := by
        have h : w ∈ P.shore ∪ P.union := by rw [hcover]; exact mem_univ _
        exact (mem_union.mp h).resolve_left hn.2
      have he := card_le_one.mp (P.five_union_cap ⟨b,eb,hb5⟩)
        v (mem_filter.mpr ⟨hvU,hv5⟩) w (mem_filter.mpr ⟨hwU,hw5⟩)
      exact hne he
    apply disjoint_left.mpr
    intro u hu hu'
    rcases hsome with hvZ | hwZ
    · have h := hprivate v hv hvZ u hu
      have hm : w ∈ lowHits G u :=
        (mem_lowHits G u w).2 ⟨((mem_fullNeighbours G w u).1 hu').1.symm,by omega⟩
      rw [h,mem_singleton] at hm
      exact hne hm.symm
    · have h := hprivate w hw hwZ u hu'
      have hm : v ∈ lowHits G u :=
        (mem_lowHits G u v).2 ⟨((mem_fullNeighbours G v u).1 hu).1.symm,by omega⟩
      rw [h,mem_singleton] at hm
      exact hne hm
  have hsub : A.biUnion (fullNeighbours G) ⊆ Q := by
    intro w hw
    obtain ⟨v,_,hvw⟩ := mem_biUnion.mp hw
    exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G v w).1 hvw).2
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  have hlow := sum_le_sum (s := A) (fun v hv =>
    five_full_count_ge_two_R41 hc ((mem_degreeClass G v 5).1 hv))
  simp only [sum_const,smul_eq_mul] at hlow
  have hQ := r72c_full_class_count hc hS hmin
  change Q.card=A.card+2 at hQ
  omega

end Main7A2.ReserveObstruction
#print axioms Main7A2.ReserveObstruction.singleton_neighbours
#print axioms Main7A2.ReserveObstruction.singleton_six_universal
#print axioms Main7A2.ReserveObstruction.shore_six_impossible
