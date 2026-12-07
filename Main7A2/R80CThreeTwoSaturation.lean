import Main7A2.R80CSixTightPrivacy
import Main7A2.AuditR99SigmaReceiverClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_clean_four (hc : SixCritical G)
    (h2 : 0<(degreeClass G 2).card) : 4≤(CleanSix G).card := by
  obtain ⟨a,ha⟩ := card_pos.mp h2
  have ha2 := (mem_degreeClass G a 2).1 ha
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(G.neighborFinset a).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,ha2]; decide)
  exact (two_support_clean_row hc ha2 ((G.mem_neighborFinset a q).1 hq)).trans (card_filter_le _ _)

theorem two_full_population_refined (hc : SixCritical G)
    (h2 : 0<(degreeClass G 2).card) :
    2*(degreeClass G 2).card+4≤(degreeClass G 6).card := by
  have h := two_support_population hc
  have h' := two_clean_four hc h2
  omega

/-- Equality at three degree-two owners and ten full vertices
forces the complete support-clean bipartite interface. -/
theorem three_two_saturation (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=3) (hQ : (degreeClass G 6).card≤10) :
    (CleanSix G).card=4 ∧ (TwoSupports G).card=6 ∧
      degreeClass G 6=TwoSupports G ∪ CleanSix G ∧
      ∀ v ∈ CleanSix G, G.neighborFinset v=TwoSupports G := by
  classical
  have hp := two_support_population hc
  have hC := two_clean_four hc (by omega)
  have hc4 : (CleanSix G).card=4 := by omega
  have hU := two_support_card hc
  have hu6 : (TwoSupports G).card=6 := by omega
  have hsub : TwoSupports G ∪ CleanSix G ⊆ degreeClass G 6 := by
    intro q hq
    rcases mem_union.mp hq with hq | hq
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
      exact (mem_degreeClass G q 6).2 (two_owner_full hc ha e)
    · exact (mem_filter.mp hq).1
  have hEq : TwoSupports G ∪ CleanSix G=degreeClass G 6 :=
    eq_of_subset_of_card_le hsub (by
      rw [card_union_of_disjoint (two_support_clean_disjoint hc),hu6,hc4]
      omega)
  refine ⟨hc4,hu6,hEq.symm,?_⟩
  intro v hv
  have hs : TwoSupports G ⊆ G.neighborFinset v := by
    intro q hq
    obtain ⟨a,ha,e⟩ := two_support_mem.mp hq
    have h := two_support_clean_row hc ha e
    have he : (CleanSix G).filter (G.Adj q)=CleanSix G :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    exact (G.mem_neighborFinset v q).2 ((mem_filter.mp (he.symm ▸ hv)).2.symm)
  exact (eq_of_subset_of_card_le hs (by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hu6]
    exact hc.degree_le_six v)).symm

theorem three_two_degree_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=3) (hQ : (degreeClass G 6).card≤10) :
    (degreeClass G 3).card=0 ∧ (degreeClass G 4).card=0 ∧
      (degreeClass G 5).card=0 ∧ (degreeClass G 6).card=10 ∧ Fintype.card V=13 := by
  classical
  obtain ⟨hC,hU,hEq,hrows⟩ := three_two_saturation hc h2 hQ
  have hdegree (v : V) : G.degree v=2 ∨ G.degree v=6 := by
    by_contra hn
    push Not at hn
    have hmin := min_degree_two hc v
    have hcap := hc.degree_le_six v
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<((G.neighborFinset v).filter (fun w => G.degree w=6)).card by
      have := full_neighbours_two hc v
      omega)
    have e := (G.mem_neighborFinset v q).1 (mem_filter.mp hq).1
    have hq6 := (mem_filter.mp hq).2
    have hqQ := (mem_degreeClass G q 6).2 hq6
    rw [hEq] at hqQ
    rcases mem_union.mp hqQ with hqU | hqC
    · obtain ⟨a,ha,ea⟩ := two_support_mem.mp hqU
      have he := two_owner_private hc ha ea.symm e.symm (by omega)
      rw [he,ha] at hn
      exact hn.1 rfl
    · have hvN := (G.mem_neighborFinset q v).2 e.symm
      rw [hrows q hqC] at hvN
      obtain ⟨a,ha,ea⟩ := two_support_mem.mp hvN
      exact hn.2 (two_owner_full hc ha ea)
  have hzero (d : ℕ) (hd : 3≤d ∧ d≤5) : (degreeClass G d).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hh := (mem_degreeClass G v d).1 hv
    rcases hdegree v with h | h <;> omega
  have h3 := hzero 3 (by decide)
  have h4 := hzero 4 (by decide)
  have h5 := hzero 5 (by decide)
  have hq : (degreeClass G 6).card=10 := by
    rw [hEq,card_union_of_disjoint (two_support_clean_disjoint hc),hU,hC]
  have ho := order_layers hc
  exact ⟨h3,h4,h5,hq,by omega⟩

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_clean_four
#print axioms Main7A2.SixDensityLocal.two_full_population_refined
#print axioms Main7A2.SixDensityLocal.three_two_saturation
#print axioms Main7A2.SixDensityLocal.three_two_degree_profile
