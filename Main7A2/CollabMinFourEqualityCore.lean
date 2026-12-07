import Main7A2.CollabMinFourEqualityPopulation
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_core_degree (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    (h5 : (degreeClass G 5).card=0) {q : V} (hq : G.degree q=6) :
    (FullRow G q).card=4 := by
  let A := SixDensityR5.neighboursOfDegree G 4 q
  have ha : A.card=2 := SixDensityR5.every_full_support_is_shared_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq hq
  have hd : Disjoint A (FullRow G q) := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h4 := ((neighboursOfDegree_mem (G:=G) 4 q w).1 hw).2
    have h6 := (mem_filter.mp hw').2
    omega
  have hN : G.neighborFinset q=A∪FullRow G q := by
    ext w
    constructor
    · intro hw
      have hlo := hmin w
      have hhi := hc.degree_le_six w
      have hn : G.degree w≠5 := by
        intro h
        have hmem := (mem_degreeClass G w 5).2 h
        rw [card_eq_zero.mp h5] at hmem
        exact notMem_empty w hmem
      by_cases h4 : G.degree w=4
      · exact mem_union_left _ ((neighboursOfDegree_mem (G:=G) 4 q w).2
          ⟨(G.mem_neighborFinset q w).1 hw,h4⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega⟩)
    · intro hw
      rcases mem_union.mp hw with hw|hw
      · exact (G.mem_neighborFinset q w).2 ((neighboursOfDegree_mem (G:=G) 4 q w).1 hw).1
      · exact (mem_filter.mp hw).1
  have hh := congrArg Finset.card hN
  rw [G.card_neighborFinset_eq_degree,hq,card_union_of_disjoint hd,ha] at hh
  omega

/-- The core complement is a perfect matching in the saturated four-quartic
failure: each full vertex has exactly one other full non-neighbour. -/
theorem min_four_equality_core_unique_nonadjacent (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    (h5 : (degreeClass G 5).card=0) (h6 : (degreeClass G 6).card=6)
    {q : V} (hq : G.degree q=6) :
    ∃ r, G.degree r=6 ∧ r≠q ∧ ¬G.Adj q r ∧
      ∀ z, G.degree z=6 → z≠q → ¬G.Adj q z → z=r := by
  let Q := degreeClass G 6
  have hqQ : q∈Q := (mem_degreeClass G q 6).2 hq
  have hsub : FullRow G q⊆Q.erase q := by
    intro v hv
    obtain ⟨hvN,hv6⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨((G.mem_neighborFinset q v).1 hvN).ne.symm,
      (mem_degreeClass G v 6).2 hv6⟩
  have hdeg := min_four_equality_core_degree hc hmin heq h5 hq
  have hn : ((Q.erase q)\FullRow G q).card=1 := by
    rw [card_sdiff_of_subset hsub,card_erase_of_mem hqQ,hdeg]
    change (degreeClass G 6).card-1-4=1
    omega
  obtain ⟨r,hr⟩ := card_eq_one.mp hn
  have hr' : r∈(Q.erase q)\FullRow G q := by rw [hr]; simp
  obtain ⟨hrQ,hrN⟩ := mem_sdiff.mp hr'
  obtain ⟨hrne,hrQ⟩ := mem_erase.mp hrQ
  refine ⟨r,(mem_degreeClass G r 6).1 hrQ,hrne,?_,?_⟩
  · intro e
    exact hrN (mem_filter.mpr ⟨(G.mem_neighborFinset q r).2 e,
      (mem_degreeClass G r 6).1 hrQ⟩)
  · intro z hz6 hzq hnz
    have hz : z∈(Q.erase q)\FullRow G q := by
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzq,(mem_degreeClass G z 6).2 hz6⟩,?_⟩
      intro h
      exact hnz ((G.mem_neighborFinset q z).1 (mem_filter.mp h).1)
    rw [hr] at hz
    exact mem_singleton.mp hz

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_core_degree
#print axioms Main7A2.Collab.min_four_equality_core_unique_nonadjacent
