import Main7A2.R82CQuarticShared
import Main7A2.AuditR101TwoStrongCommonForm
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_two_eight_saturation (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8) :
    (CleanSix G).card=4 ∧ (TwoSupports G).card=4 ∧
      degreeClass G 6=TwoSupports G ∪ CleanSix G ∧
      ∀ q ∈ TwoSupports G, ∀ c ∈ CleanSix G, G.Adj q c := by
  classical
  have hp := two_support_population hc
  have hC := two_clean_four hc (by omega)
  have hc4 : (CleanSix G).card=4 := by omega
  have hU := two_support_card hc
  have hu4 : (TwoSupports G).card=4 := by omega
  have hs : TwoSupports G ∪ CleanSix G ⊆ degreeClass G 6 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp h
      exact (mem_degreeClass G q 6).2 (two_owner_full hc ha e)
    · exact (mem_filter.mp h).1
  have he := eq_of_subset_of_card_le hs (by
    rw [card_union_of_disjoint (two_support_clean_disjoint hc),hu4,hc4,hQ])
  refine ⟨hc4,hu4,he.symm,?_⟩
  intro q hq c hc'
  obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
  have h := two_support_clean_row hc ha e
  have hf : (CleanSix G).filter (G.Adj q)=CleanSix G :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact (mem_filter.mp (hf.symm ▸ hc')).2

theorem five_avoids_two_support (hc : SixCritical G) {v q : V}
    (hv : G.degree v=5) (hq : q ∈ TwoSupports G) : ¬ G.Adj v q := by
  intro e
  obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
  have he := two_owner_private hc ha ea.symm e.symm (by omega)
  rw [he,ha] at hv
  omega

theorem two_two_eight_five_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0)
    {v : V} (hv : v∈degreeClass G 5) :
    2≤neighboursIn G (CleanSix G) v ∧
      6≤neighboursIn G (CleanSix G) v+((degreeClass G 5).card:ℤ) := by
  classical
  obtain ⟨hC,hU,he,hcross⟩ := two_two_eight_saturation hc h2 hQ
  have hv5 := (mem_degreeClass G v 5).1 hv
  have hs : FullRow G v ⊆ CleanSix G := by
    intro q hq
    obtain ⟨hqN,hq6⟩ := mem_filter.mp hq
    have h := (mem_degreeClass G q 6).2 hq6
    rw [he] at h
    exact (mem_union.mp h).resolve_left (fun h => five_avoids_two_support hc hv5 h ((G.mem_neighborFinset v q).1 hqN))
  have hF := full_neighbours_two hc v
  have hf := card_le_card hs
  have hrow : FullRow G v=(CleanSix G).filter (G.Adj v) := by
    apply eq_of_subset_of_card_le
    · intro q hq
      exact mem_filter.mpr ⟨hs hq,(G.mem_neighborFinset v q).1 (mem_filter.mp hq).1⟩
    · apply card_le_card
      intro q hq
      exact mem_filter.mpr ⟨(G.mem_neighborFinset v q).2 (mem_filter.mp hq).2,
        (mem_degreeClass G q 6).1 (mem_filter.mp (mem_filter.mp hq).1).1⟩
  have hN : G.neighborFinset v ⊆ (CleanSix G).filter (G.Adj v) ∪ (degreeClass G 5).erase v := by
    intro q hq
    have e := (G.mem_neighborFinset v q).1 hq
    have hsum := (edge_minimal hc).adj_degree_sum_ge e
    have hcap := hc.degree_le_six q
    have hmin := min_degree_two hc q
    have hq5 : G.degree q=5 ∨ G.degree q=6 := by
      by_contra hn
      have hh : G.degree q=3 ∨ G.degree q=4 := by omega
      rcases hh with h | h
      · have hp := card_pos.mpr (show (degreeClass G 3).Nonempty from ⟨q,(mem_degreeClass G q 3).2 h⟩)
        omega
      · have hp := card_pos.mpr (show (degreeClass G 4).Nonempty from ⟨q,(mem_degreeClass G q 4).2 h⟩)
        omega
    rcases hq5 with h | h
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,(mem_degreeClass G q 5).2 h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hs (mem_filter.mpr ⟨hq,h⟩),e⟩)
  have hcard := card_le_card hN
  have hbound := card_union_le ((CleanSix G).filter (G.Adj v)) ((degreeClass G 5).erase v)
  rw [card_erase_of_mem hv] at hbound
  rw [SimpleGraph.card_neighborFinset_eq_degree,hv5] at hcard
  change 2≤(FullRow G v).card at hF
  rw [hrow] at hF
  rw [r35c_neighboursIn_card]
  have hpos := card_pos.mpr (show (degreeClass G 5).Nonempty from ⟨v,hv⟩)
  omega

theorem two_two_eight_clean_capacity (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8) :
    edgesBetween G (degreeClass G 5) (CleanSix G)≤8 := by
  classical
  obtain ⟨hC,hU,he,hcross⟩ := two_two_eight_saturation hc h2 hQ
  have hp (c : V) (hc' : c∈CleanSix G) : neighboursIn G (degreeClass G 5) c≤2 := by
    have hs : TwoSupports G ⊆ G.neighborFinset c :=
      fun q hq => (G.mem_neighborFinset c q).2 (hcross q hq c hc').symm
    have ht : (degreeClass G 5).filter (G.Adj c) ⊆ G.neighborFinset c :=
      fun v hv => (G.mem_neighborFinset c v).2 (mem_filter.mp hv).2
    have hd : Disjoint (TwoSupports G) ((degreeClass G 5).filter (G.Adj c)) := by
      apply disjoint_left.mpr
      intro q hq hq'
      obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
      have h6 := two_owner_full hc ha e
      have h5 := (mem_degreeClass G q 5).1 (mem_filter.mp hq').1
      omega
    have hh := card_le_card (union_subset hs ht)
    rw [card_union_of_disjoint hd,hU,SimpleGraph.card_neighborFinset_eq_degree] at hh
    have h6 := (mem_degreeClass G c 6).1 (mem_filter.mp hc').1
    rw [r35c_neighboursIn_card]
    omega
  have h := sum_le_sum (s:=CleanSix G) hp
  simp only [sum_const,nsmul_eq_mul] at h
  change edgesBetween G (CleanSix G) (degreeClass G 5)≤((CleanSix G).card:ℤ)*2 at h
  rw [edgesBetween_comm G (CleanSix G) (degreeClass G 5),hC] at h
  norm_num at h
  exact h

theorem two_two_eight_five_population (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card=8)
    (h3 : (degreeClass G 3).card=0) (h4 : (degreeClass G 4).card=0) :
    (degreeClass G 5).card=0 ∨ (degreeClass G 5).card=2 ∨ (degreeClass G 5).card=4 := by
  classical
  let W := degreeClass G 5
  have hcap := two_two_eight_clean_capacity hc h2 hQ
  change edgesBetween G W (CleanSix G)≤8 at hcap
  have hp := sum_le_sum (s:=W) (fun v hv => (two_two_eight_five_row hc h2 hQ h3 h4 hv).1)
  simp only [sum_const,nsmul_eq_mul] at hp
  change ((W.card:ℤ))*2≤edgesBetween G W (CleanSix G) at hp
  have hw : W.card≤4 := by omega
  have hp' := sum_le_sum (s:=W) (fun v hv => show (6:ℤ)-(W.card:ℤ)≤neighboursIn G (CleanSix G) v by
    have h := (two_two_eight_five_row hc h2 hQ h3 h4 hv).2
    change 6≤neighboursIn G (CleanSix G) v+(W.card:ℤ) at h
    omega)
  simp only [sum_const,nsmul_eq_mul] at hp'
  change (W.card:ℤ)*(6-(W.card:ℤ))≤edgesBetween G W (CleanSix G) at hp'
  have h1 : W.card≠1 := by
    intro h
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<W.card by omega)
    have hh := (two_two_eight_five_row hc h2 hQ h3 h4 hv).2
    change 6≤neighboursIn G (CleanSix G) v+(W.card:ℤ) at hh
    have hC := (two_two_eight_saturation hc h2 hQ).1
    have hle := card_filter_le (CleanSix G) (G.Adj v)
    rw [r35c_neighboursIn_card] at hh
    omega
  change W.card=0 ∨ W.card=2 ∨ W.card=4
  interval_cases h : W.card <;> simp_all <;> omega

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_two_eight_saturation
#print axioms Main7A2.SixDensityLocal.five_avoids_two_support
#print axioms Main7A2.SixDensityLocal.two_two_eight_five_row
#print axioms Main7A2.SixDensityLocal.two_two_eight_clean_capacity
#print axioms Main7A2.SixDensityLocal.two_two_eight_five_population
