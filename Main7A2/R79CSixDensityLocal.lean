import Main7A2.R78CMainGateway
import Main7A2.AuditR98HalfSigmaMarks
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The public six-critical contract entails actual edge minimality. -/
theorem edge_minimal (hc : SixCritical G) : EdgeMinimalObstruction G 6 := by
  refine ⟨hc.no_six_colour,?_⟩
  intro J hJ
  have hback : ¬ G ≤ J := not_le_of_gt hJ
  change ¬ (∀ ⦃v w : V⦄, G.Adj v w → J.Adj v w) at hback
  push Not at hback
  obtain ⟨v,w,e,hn⟩ := hback
  apply (hc.edge_deletion_six_colour e).mono
  intro a b hab
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hJ.le hab,?_⟩
  intro h
  have he := Set.mem_singleton_iff.mp h
  rcases (Sym2.mk_eq_mk_iff (p := (a,b)) (q := (v,w))).mp he with h | h
  · have ha : a=v := congrArg Prod.fst h
    have hb : b=w := congrArg Prod.snd h
    exact hn (ha ▸ hb ▸ hab)
  · have ha : a=w := congrArg Prod.fst h
    have hb : b=v := congrArg Prod.snd h
    exact hn (ha ▸ hb ▸ hab.symm)

theorem min_degree_two (hc : SixCritical G) (v : V) : 2 ≤ G.degree v := by
  classical
  by_contra hn
  have hnone (w : V) : ¬ G.Adj v w := by
    intro e
    have h := (edge_minimal hc).adj_degree_sum_ge e
    have hw := hc.degree_le_six w
    omega
  obtain ⟨w,hw⟩ := hc.has_degree_six
  have hne : v ≠ w := by intro h; rw [h,hw] at hn; omega
  have hreach : G.Reachable v w := hc.connected.preconnected v w
  have hclosed {z : V} (h : Relation.ReflTransGen G.Adj v z) : z=v := by
    induction h with
    | refl => rfl
    | tail _ e ih => subst_vars; exact False.elim (hnone _ e)
  exact hne (hclosed ((G.reachable_iff_reflTransGen v w).1 hreach)).symm

theorem full_neighbours_two (hc : SixCritical G) (v : V) :
    2 ≤ ((G.neighborFinset v).filter (fun w => G.degree w=6)).card := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; have := min_degree_two hc v; omega)
  exact (edge_minimal hc).two_full_neighbours_of_nonisolated hc.degree_le_six
    ⟨w,(G.mem_neighborFinset v w).1 hw⟩

theorem full_count_three (hc : SixCritical G) : 3 ≤ (degreeClass G 6).card :=
  (edge_minimal hc).three_full_candidates hc.degree_le_six _ (fun v hv => (mem_degreeClass G v 6).2 hv)

/-- One vertex of degree d forces at least 8-d full vertices. -/
theorem full_count_low (hc : SixCritical G) (v : V) :
    8 ≤ G.degree v + (degreeClass G 6).card := by
  classical
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < ((G.neighborFinset v).filter (fun w => G.degree w=6)).card by
    have := full_neighbours_two hc v; omega)
  have hq6 := (mem_filter.mp hq).2
  have e := ((G.mem_neighborFinset v q).1 (mem_filter.mp hq).1).symm
  have hv := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
  have hs : (G.neighborFinset q).filter (fun w => G.degree w=6 ∧ w≠v) ⊆ (degreeClass G 6).erase q := by
    intro w hw
    have ew := (G.mem_neighborFinset q w).1 (mem_filter.mp hw).1
    exact mem_erase.mpr ⟨ew.ne.symm,(mem_degreeClass G w 6).2 (mem_filter.mp hw).2.1⟩
  have hh := card_le_card hs
  rw [card_erase_of_mem ((mem_degreeClass G q 6).2 hq6)] at hh
  have hpos := card_pos.mpr (show (degreeClass G 6).Nonempty from ⟨q,(mem_degreeClass G q 6).2 hq6⟩)
  omega

def LowFour (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v≤4)

theorem excess_layers (hc : SixCritical G) :
    2*edgeCount G-5*vertexCount (V := V) =
      ((degreeClass G 6).card:ℤ)-3*(degreeClass G 2).card-2*(degreeClass G 3).card-(degreeClass G 4).card := by
  classical
  rw [← inducedExcess_univ_eq_twice_edges_sub G 5]
  unfold inducedExcess
  simp only [neighboursIn_univ]
  have hp (v : V) : (G.degree v:ℤ)-5 =
      (if G.degree v=6 then (1:ℤ) else 0) -
      (if G.degree v=2 then 3 else 0) -
      (if G.degree v=3 then 2 else 0) -
      (if G.degree v=4 then 1 else 0) := by
    have h1 := min_degree_two hc v
    have h2 := hc.degree_le_six v
    split_ifs <;> omega
  simp_rw [hp]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_filter,← sum_filter,← sum_filter,← sum_filter]
  simp [degreeClass]
  ring

theorem excess_low_debt (hc : SixCritical G) :
    2*edgeCount G-5*vertexCount (V := V) =
      ((degreeClass G 6).card:ℤ) - ∑ v ∈ LowFour G, (5-(G.degree v:ℤ)) := by
  classical
  rw [← inducedExcess_univ_eq_twice_edges_sub G 5]
  unfold inducedExcess
  simp only [neighboursIn_univ]
  have hp (v : V) : (G.degree v:ℤ)-5 =
      (if G.degree v=6 then (1:ℤ) else 0) -
      (if G.degree v≤4 then 5-(G.degree v:ℤ) else 0) := by
    have h1 := min_degree_two hc v
    have h2 := hc.degree_le_six v
    split_ifs <;> omega
  simp_rw [hp]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [degreeClass,LowFour]

/-- All zero- and one-low-owner cases of LMZ are already closed
by ordinary VAL, independent of graph order. -/
theorem density_one_low (hc : SixCritical G) (hL : (LowFour G).card≤1) :
    3 ≤ 2*edgeCount G-5*vertexCount (V := V) := by
  classical
  rw [excess_low_debt hc]
  by_cases h0 : LowFour G=∅
  · rw [h0,sum_empty]
    have := full_count_three hc
    omega
  · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr h0
    have he : LowFour G={v} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv) (by rw [card_singleton]; exact hL)).symm
    rw [he,sum_singleton]
    have := full_count_low hc v
    omega

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.edge_minimal
#print axioms Main7A2.SixDensityLocal.min_degree_two
#print axioms Main7A2.SixDensityLocal.full_neighbours_two
#print axioms Main7A2.SixDensityLocal.full_count_three
#print axioms Main7A2.SixDensityLocal.full_count_low
#print axioms Main7A2.SixDensityLocal.excess_layers
#print axioms Main7A2.SixDensityLocal.excess_low_debt
#print axioms Main7A2.SixDensityLocal.density_one_low
