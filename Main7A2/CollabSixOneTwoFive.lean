import Main7A2.CollabSixOneTwoRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_two_clean_support_count (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {c : V} (hcC : c∈CleanSix G) :
    neighboursIn G (TwoSupports G) c=2 := by
  classical
  obtain ⟨hP,hC,_⟩ := one_two_populations hc h2 hQ hbad
  have he : (TwoSupports G).filter (G.Adj c)=TwoSupports G := by
    ext p
    constructor
    · exact fun h => (mem_filter.mp h).1
    · intro hp
      obtain ⟨z,hz,e⟩ := two_support_mem.mp hp
      have h := two_support_clean_row hc hz e
      have hf : (CleanSix G).filter (G.Adj p)=CleanSix G :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      exact mem_filter.mpr ⟨hp,((mem_filter.mp (hf.symm ▸ hcC)).2).symm⟩
  rw [r35c_neighboursIn_card,he,hP]
  norm_num

theorem one_two_active_clean_lower (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    2≤neighboursIn G (CleanSix G) q := by
  classical
  have hR := (one_two_populations hc h2 hQ hbad).2.2
  have h := one_two_active_full_count hc h2 hQ hbad hq
  have hd : Disjoint (TwoSupports G ∪ CleanSix G) (activeSix G) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  rw [six_population_union hc,neighboursIn_disjoint_union G hd,
    neighboursIn_disjoint_union G (two_support_clean_disjoint hc),active_two_zero hc hq,zero_add] at h
  have hs : (activeSix G).filter (G.Adj q) ⊆ (activeSix G).erase q :=
    fun v hv => mem_erase.mpr ⟨(mem_filter.mp hv).2.ne.symm,(mem_filter.mp hv).1⟩
  have hh := card_le_card hs
  rw [card_erase_of_mem hq,hR] at hh
  simp only [r35c_neighboursIn_card] at h ⊢
  omega

theorem one_two_five_clean_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {v : V} (hv : v∈degreeClass G 5) :
    2≤neighboursIn G (CleanSix G) v ∧
    6≤neighboursIn G (CleanSix G) v+((degreeClass G 5).card:ℤ) := by
  classical
  have hv5 := (mem_degreeClass G v 5).1 hv
  obtain ⟨h3,h4,_,_⟩ := one_two_unique_bad_profile hc h2 hQ hbad
  have hN : G.neighborFinset v ⊆ (CleanSix G).filter (G.Adj v) ∪ (degreeClass G 5).erase v := by
    intro w hw
    have e := (G.mem_neighborFinset v w).1 hw
    have hsum := (edge_minimal hc).adj_degree_sum_ge e
    have hm := min_degree_two hc w
    have hcap := hc.degree_le_six w
    have hdeg : G.degree w=5 ∨ G.degree w=6 := by
      by_contra hn
      have hd : G.degree w=3 ∨ G.degree w=4 := by omega
      rcases hd with hd|hd
      · have hh := (G.mem_neighborFinset w v).2 e.symm
        rw [one_two_cubic_exact hc h2 hQ hbad hd] at hh
        have h := (mem_filter.mp (mem_sdiff.mp hh).1).2
        omega
      · have hh := card_pos.mpr (show (degreeClass G 4).Nonempty from ⟨w,(mem_degreeClass G w 4).2 hd⟩)
        omega
    rcases hdeg with h|h
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,(mem_degreeClass G w 5).2 h⟩)
    · have hw6 : w∈degreeVertices G 6 := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [six_population_union hc] at hw6
      rcases mem_union.mp hw6 with h'|h'
      · rcases mem_union.mp h' with hp|hc'
        · exact (five_avoids_two_support hc hv5 hp e).elim
        · exact mem_union_left _ (mem_filter.mpr ⟨hc',e⟩)
      · exact (one_two_five_avoids_active hc h2 hQ hbad hv5 h' e).elim
  have hcard := card_le_card hN
  have hbound := card_union_le ((CleanSix G).filter (G.Adj v)) ((degreeClass G 5).erase v)
  rw [card_erase_of_mem hv] at hbound
  rw [G.card_neighborFinset_eq_degree,hv5] at hcard
  have hF := full_neighbours_two hc v
  have hsub : FullRow G v ⊆ (CleanSix G).filter (G.Adj v) := by
    intro w hw
    obtain ⟨hwN,hw6⟩ := mem_filter.mp hw
    rcases mem_union.mp (hN hwN) with h|h
    · exact h
    · have h5 := (mem_degreeClass G w 5).1 (mem_erase.mp h).2
      omega
  have hf := card_le_card hsub
  change 2≤(FullRow G v).card at hF
  rw [r35c_neighboursIn_card]
  have hpos := card_pos.mpr (show (degreeClass G 5).Nonempty from ⟨v,hv⟩)
  omega

theorem one_two_clean_capacity (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    edgesBetween G (activeSix G) (CleanSix G)+
      edgesBetween G (degreeClass G 5) (CleanSix G)≤16 := by
  classical
  let P := TwoSupports G
  let C := CleanSix G
  let R := activeSix G
  let W := degreeClass G 5
  have hC := (one_two_populations hc h2 hQ hbad).2.1
  have hRW : Disjoint R W := by
    apply disjoint_left.mpr
    intro v hv hw
    have := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have := (mem_degreeClass G v 5).1 hw
    omega
  have hP : Disjoint P (R∪W) := by
    apply disjoint_left.mpr
    intro v hv hw
    rcases mem_union.mp hw with hw|hw
    · exact (mem_sdiff.mp hw).2 (mem_union_left _ hv)
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp hv
      have := two_owner_full hc ha e
      have := (mem_degreeClass G v 5).1 hw
      omega
  have hrow (c : V) (hcC : c∈C) : neighboursIn G R c+neighboursIn G W c≤4 := by
    have hh := disjoint_rows_le_degree (G:=G) P (R∪W) hP c
    rw [neighboursIn_disjoint_union G hRW,one_two_clean_support_count hc h2 hQ hbad hcC] at hh
    have := hc.degree_le_six c
    omega
  have hh := sum_le_sum (s:=C) hrow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  change edgesBetween G C R+edgesBetween G C W≤(C.card:ℤ)*4 at hh
  rw [edgesBetween_comm G C R,edgesBetween_comm G C W] at hh
  change C.card=4 at hC
  change edgesBetween G R C+edgesBetween G W C≤16
  omega

theorem one_two_five_population (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (degreeClass G 5).card=0 ∨ (degreeClass G 5).card=2 ∨ (degreeClass G 5).card=4 := by
  classical
  let R := activeSix G
  let C := CleanSix G
  let W := degreeClass G 5
  have hR := (one_two_populations hc h2 hQ hbad).2.2
  have hr := sum_le_sum (s:=R) (fun q hq => one_two_active_clean_lower hc h2 hQ hbad hq)
  simp only [sum_const,nsmul_eq_mul] at hr
  change (R.card:ℤ)*2≤edgesBetween G R C at hr
  have hw := sum_le_sum (s:=W) (fun v hv => (one_two_five_clean_row hc h2 hQ hbad hv).1)
  simp only [sum_const,nsmul_eq_mul] at hw
  change (W.card:ℤ)*2≤edgesBetween G W C at hw
  have hcap := one_two_clean_capacity hc h2 hQ hbad
  change edgesBetween G R C+edgesBetween G W C≤16 at hcap
  change R.card=3 at hR
  have hW : W.card≤5 := by omega
  obtain ⟨h3,h4,h6,_⟩ := one_two_unique_bad_profile hc h2 hQ hbad
  have he := excess_layers hc
  have hn := order_layers hc
  unfold vertexCount at he
  change (degreeClass G 5).card≤5 at hW
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_clean_support_count
#print axioms Main7A2.Collab.one_two_active_clean_lower
#print axioms Main7A2.Collab.one_two_five_clean_row
#print axioms Main7A2.Collab.one_two_clean_capacity
#print axioms Main7A2.Collab.one_two_five_population
