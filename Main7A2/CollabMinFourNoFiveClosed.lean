import Main7A2.CollabMinFourSmallPopulation
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_no_five_degrees (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0) (v : V) :
    G.degree v=4 ∨ G.degree v=6 := by
  have hn : G.degree v≠5 := by
    intro h
    have hm := (mem_degreeClass G v 5).2 h
    rw [card_eq_zero.mp h5] at hm
    exact notMem_empty v hm
  have := hmin v
  have := hc.degree_le_six v
  omega

theorem min_four_no_five_full_crowd (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0)
    (h6 : (degreeClass G 6).card≤5) {q : V} (hq : G.degree q=6) :
    2≤(SixDensityR5.neighboursOfDegree G 4 q).card := by
  let Q := degreeClass G 6
  let N := SixDensityR5.neighboursOfDegree G 4 q
  have hqQ : q∈Q := (mem_degreeClass G q 6).2 hq
  have hs : G.neighborFinset q⊆N∪Q.erase q := by
    intro w hw
    have e := (G.mem_neighborFinset q w).1 hw
    rcases min_four_no_five_degrees hc hmin h5 w with hd|hd
    · exact mem_union_left _ ((neighboursOfDegree_mem (G:=G) 4 q w).2 ⟨e,hd⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,(mem_degreeClass G w 6).2 hd⟩)
  have hl := card_le_card hs
  have hu := card_union_le N (Q.erase q)
  rw [card_erase_of_mem hqQ] at hu
  rw [G.card_neighborFinset_eq_degree,hq] at hl
  change Q.card≤5 at h6
  change 2≤N.card
  omega

theorem min_four_no_five_quartic_three (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0)
    (h6 : (degreeClass G 6).card≤5) {a : V} (ha : G.degree a=4) :
    3≤(FullRow G a).card := by
  have hlo := full_neighbours_two hc a
  change 2≤(FullRow G a).card at hlo
  by_contra hn
  have hrow : (FullRow G a).card=2 := by omega
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(FullRow G a).card by omega)
  have hq6 := (mem_filter.mp hq).2
  rw [fullRow_eq_neighboursOfDegree6] at hrow hq
  have hp := six_density_two_private hc ha hrow hq
  have hh := min_four_no_five_full_crowd hc hmin h5 h6 hq6
  omega

theorem min_four_no_five_crowd_two (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0)
    (h4 : (degreeClass G 4).card≤3) (h6 : (degreeClass G 6).card≤5)
    {q : V} (hq : G.degree q=6) :
    (SixDensityR5.neighboursOfDegree G 4 q).card=2 := by
  let N := SixDensityR5.neighboursOfDegree G 4 q
  have hlo := min_four_no_five_full_crowd hc hmin h5 h6 hq
  have hs : N⊆degreeClass G 4 := fun a ha =>
    (mem_degreeClass G a 4).2 ((neighboursOfDegree_mem (G:=G) 4 q a).1 ha).2
  have hhi := card_le_card hs
  change 2≤N.card at hlo
  change N.card=2
  by_contra hn
  have hc3 : N.card=3 := by omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<N.card by omega)
  obtain ⟨e,ha4⟩ := (neighboursOfDegree_mem (G:=G) 4 q a).1 ha
  have hqA : q∈SixDensityR5.neighboursOfDegree G 6 a :=
    (neighboursOfDegree_mem (G:=G) 6 a q).2 ⟨e.symm,hq⟩
  have hrow := min_four_no_five_quartic_three hc hmin h5 h6 ha4
  rw [fullRow_eq_neighboursOfDegree6] at hrow
  have hpos : 0<((SixDensityR5.neighboursOfDegree G 6 a).erase q).card := by
    rw [card_erase_of_mem hqA]
    omega
  obtain ⟨p,hp⟩ := card_pos.mp hpos
  obtain ⟨hpq,hpA⟩ := mem_erase.mp hp
  have hpriv := (six_density_four_privacy hc).crowd_private a ha4 q hqA hc3 p hpA hpq
  have hp6 := ((neighboursOfDegree_mem (G:=G) 6 a p).1 hpA).2
  have hplo := min_four_no_five_full_crowd hc hmin h5 h6 hp6
  omega

theorem min_four_three_quartics_no_fives (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0)
    (h4 : (degreeClass G 4).card=3) (h6 : (degreeClass G 6).card=5) : False := by
  let A := degreeClass G 4
  let Q := degreeClass G 6
  have hAc : A.card=3 := h4
  have hQc : Q.card=5 := h6
  have hrow (q : V) (hq : q∈Q) : neighboursIn G A q=2 := by
    have h := min_four_no_five_crowd_two hc hmin h5 (by omega) (by omega)
      ((mem_degreeClass G q 6).1 hq)
    have he : SixDensityR5.neighboursOfDegree G 4 q=A.filter (G.Adj q) := by
      ext v
      simp [SixDensityR5.neighboursOfDegree,A,degreeClass,and_comm]
    rw [he] at h
    rw [r35c_neighboursIn_card,h]
    norm_num
  have hsum : edgesBetween G A Q=10 := by
    rw [edgesBetween_comm G A Q]
    change (∑ q∈Q,neighboursIn G A q)=10
    calc
      _ = ∑ _q∈Q,(2:ℤ) := sum_congr rfl hrow
      _ = _ := by simp [hQc]
  have hpair : ∃ a b, G.degree a=4 ∧ G.degree b=4 ∧ G.Adj a b := by
    by_contra hn
    have hfull (a : V) (ha : a∈A) : neighboursIn G Q a=4 := by
      have ha4 := (mem_degreeClass G a 4).1 ha
      have he : Q.filter (G.Adj a)=G.neighborFinset a := by
        ext v
        constructor
        · intro hv
          exact (G.mem_neighborFinset a v).2 (mem_filter.mp hv).2
        · intro hv
          have e := (G.mem_neighborFinset a v).1 hv
          have hv6 : G.degree v=6 := by
            rcases min_four_no_five_degrees hc hmin h5 v with hd|hd
            · exact (hn ⟨a,v,ha4,hd,e⟩).elim
            · exact hd
          exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,e⟩
      rw [r35c_neighboursIn_card,he,G.card_neighborFinset_eq_degree,ha4]
      norm_num
    have hsum' : edgesBetween G A Q=12 := by
      change (∑ a∈A,neighboursIn G Q a)=12
      calc
        _ = ∑ _a∈A,(4:ℤ) := sum_congr rfl hfull
        _ = _ := by simp [hAc]
    omega
  obtain ⟨a,b,ha,hb,eab⟩ := hpair
  have haA : a∈A := (mem_degreeClass G a 4).2 ha
  have hbA : b∈A := (mem_degreeClass G b 4).2 hb
  have hbrem : b∈A.erase a := mem_erase.mpr ⟨eab.ne.symm,hbA⟩
  have hrem : 0<((A.erase a).erase b).card := by
    rw [card_erase_of_mem hbrem,card_erase_of_mem haA,hAc]
    decide
  obtain ⟨c,hc'⟩ := card_pos.mp hrem
  have hcb := (mem_erase.mp hc').1
  have hca := (mem_erase.mp (mem_erase.mp hc').2).1
  have hc4 := (mem_degreeClass G c 4).1 (mem_erase.mp (mem_erase.mp hc').2).2
  have hdis : Disjoint (FullRow G a) (FullRow G c) := by
    apply disjoint_left.mpr
    intro q hqa hqc
    obtain ⟨hqaN,hq6⟩ := mem_filter.mp hqa
    have eaq := (G.mem_neighborFinset a q).1 hqaN
    have ecq := (G.mem_neighborFinset c q).1 (mem_filter.mp hqc).1
    have hh := four_pair_support_private hc ha hb eab.symm hq6 eaq ecq.symm (by omega)
    exact hh.elim hca hcb
  have hs (v : V) : FullRow G v⊆Q := fun q hq => (mem_degreeClass G q 6).2 (mem_filter.mp hq).2
  have hcard := card_le_card (union_subset (hs a) (hs c))
  rw [card_union_of_disjoint hdis,hQc] at hcard
  have h1 := min_four_no_five_quartic_three hc hmin h5 (by omega) ha
  have h2 := min_four_no_five_quartic_three hc hmin h5 (by omega) hc4
  omega

/-- The six-vertex profile violates the elementary degree bound. -/
theorem min_four_two_quartics_no_fives (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) (h5 : (degreeClass G 5).card=0)
    (h4 : (degreeClass G 4).card=2) (h6 : (degreeClass G 6).card=4) : False := by
  have hu : (degreeClass G 4)∪(degreeClass G 6)=univ := by
    apply eq_univ_of_forall
    intro v
    rcases min_four_no_five_degrees hc hmin h5 v with h|h
    · exact mem_union_left _ ((mem_degreeClass G v 4).2 h)
    · exact mem_union_right _ ((mem_degreeClass G v 6).2 h)
  have hd : Disjoint (degreeClass G 4) (degreeClass G 6) := by
    apply disjoint_left.mpr
    intro v h h'
    have := (mem_degreeClass G v 4).1 h
    have := (mem_degreeClass G v 6).1 h'
    omega
  have hh := congrArg Finset.card hu
  rw [card_union_of_disjoint hd,h4,h6,card_univ] at hh
  obtain ⟨q,hq⟩ := hc.has_degree_six
  have hsub : G.neighborFinset q⊆univ.erase q := by
    intro v hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset q v).1 hv).ne.symm,mem_univ _⟩
  have hle := card_le_card hsub
  rw [G.card_neighborFinset_eq_degree,hq,card_erase_of_mem (mem_univ q),card_univ] at hle
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_three_quartics_no_fives
#print axioms Main7A2.Collab.min_four_two_quartics_no_fives
