import Main7A2.CollabSixOneTwoQuartic
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem one_two_populations (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (TwoSupports G).card=2 ∧ (CleanSix G).card=4 ∧ (activeSix G).card=3 := by
  obtain ⟨_,_,h6,hR⟩ := one_two_unique_bad_profile hc h2 hQ hbad
  have h := active_six_card hc
  have hp := SixDensityLocal.two_support_card hc
  omega

theorem one_two_cubic_exact (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {a : V} (ha : G.degree a=3) :
    G.neighborFinset a=activeSix G := by
  have h := one_two_no_two_full hc h2 hQ hbad (a:=a) (by omega) (by omega)
  have hR := (one_two_populations hc h2 hQ hbad).2.2
  have he := eq_of_subset_of_card_le (fullRow_active_subset hc (a:=a) (by omega) (by omega)) (by omega)
  have hN : G.neighborFinset a=FullRow G a := by
    symm
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [G.card_neighborFinset_eq_degree,ha]
    exact h
  exact hN.trans he

theorem one_two_active_cubic_count (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    neighboursIn G (degreeClass G 3) q=2 := by
  classical
  have h3 := (one_two_unique_bad_profile hc h2 hQ hbad).1
  have he : (degreeClass G 3).filter (G.Adj q)=degreeClass G 3 := by
    ext a
    constructor
    · exact fun h => (mem_filter.mp h).1
    · intro ha
      refine mem_filter.mpr ⟨ha,?_⟩
      have h := one_two_cubic_exact hc h2 hQ hbad ((mem_degreeClass G a 3).1 ha)
      exact ((G.mem_neighborFinset a q).1 (h.symm ▸ hq)).symm
  rw [r35c_neighboursIn_card,he,h3]
  norm_num

theorem one_two_active_full_count (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    neighboursIn G (degreeVertices G 6) q=4 := by
  classical
  have h3 := (one_two_unique_bad_profile hc h2 hQ hbad).1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<(degreeClass G 3).card by omega)
  have ha3 := (mem_degreeClass G a 3).1 ha
  have he := one_two_cubic_exact hc h2 hQ hbad ha3
  have ea := ((G.mem_neighborFinset a q).1 (he.symm ▸ hq)).symm
  have hl := six_full_row_of_low hc ea (by omega)
  have hd : Disjoint (degreeClass G 3) (degreeVertices G 6) := by
    apply disjoint_left.mpr
    intro v hv hw
    have := (mem_degreeClass G v 3).1 hv
    have := (mem_filter.mp hw).2
    omega
  have h := disjoint_rows_le_degree (G:=G) (degreeClass G 3) (degreeVertices G 6) hd q
  rw [one_two_active_cubic_count hc h2 hQ hbad hq] at h
  have hcap := hc.degree_le_six q
  omega

theorem one_two_active_neighbours (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {q : V} (hq : q∈activeSix G) :
    G.neighborFinset q=(degreeClass G 3) ∪
      ((CleanSix G ∪ activeSix G).filter (G.Adj q)) := by
  classical
  let A := degreeClass G 3
  let T := (CleanSix G ∪ activeSix G).filter (G.Adj q)
  have h3 := (one_two_unique_bad_profile hc h2 hQ hbad).1
  have hAf : A.filter (G.Adj q)=A := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    have h := one_two_active_cubic_count hc h2 hQ hbad hq
    rw [r35c_neighboursIn_card] at h
    change ((A.filter (G.Adj q)).card:ℤ)=2 at h
    change A.card=2 at h3
    omega
  have hd : Disjoint (TwoSupports G ∪ CleanSix G) (activeSix G) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h)
  have hCR : Disjoint (CleanSix G) (activeSix G) :=
    disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 (mem_union_right _ h))
  have h := one_two_active_full_count hc h2 hQ hbad hq
  rw [six_population_union hc,neighboursIn_disjoint_union G hd,
    neighboursIn_disjoint_union G (two_support_clean_disjoint hc),active_two_zero hc hq,zero_add,
    ← neighboursIn_disjoint_union G hCR,r35c_neighboursIn_card] at h
  change (T.card:ℤ)=4 at h
  have hAT : Disjoint A T := by
    apply disjoint_left.mpr
    intro v hv ht
    have hv3 := (mem_degreeClass G v 3).1 hv
    rcases mem_union.mp (mem_filter.mp ht).1 with h|h
    · have := (mem_degreeClass G v 6).1 (mem_filter.mp h).1
      omega
    · have := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega
  have hsub : A∪T ⊆ G.neighborFinset q := by
    intro v hv
    apply (G.mem_neighborFinset q v).2
    rcases mem_union.mp hv with hv|hv
    · exact (mem_filter.mp (hAf.symm ▸ hv)).2
    · exact (mem_filter.mp hv).2
  exact (eq_of_subset_of_card_le hsub (by
    rw [G.card_neighborFinset_eq_degree,card_union_of_disjoint hAT]
    have hcap := hc.degree_le_six q
    change A.card=2 at h3
    omega)).symm

theorem one_two_five_avoids_active (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    {v q : V} (hv : G.degree v=5) (hq : q∈activeSix G) : ¬G.Adj v q := by
  intro e
  have hvN := (G.mem_neighborFinset q v).2 e.symm
  rw [one_two_active_neighbours hc h2 hQ hbad hq] at hvN
  rcases mem_union.mp hvN with h|h
  · have := (mem_degreeClass G v 3).1 h
    omega
  · rcases mem_union.mp (mem_filter.mp h).1 with h|h
    · have := (mem_degreeClass G v 6).1 (mem_filter.mp h).1
      omega
    · have := (mem_filter.mp (mem_sdiff.mp h).1).2
      omega

end Main7A2.Collab
#print axioms Main7A2.Collab.one_two_populations
#print axioms Main7A2.Collab.one_two_cubic_exact
#print axioms Main7A2.Collab.one_two_active_cubic_count
#print axioms Main7A2.Collab.one_two_active_full_count
#print axioms Main7A2.Collab.one_two_active_neighbours
#print axioms Main7A2.Collab.one_two_five_avoids_active
