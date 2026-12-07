import Main7A2.CollabSixDensityFour
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} [DecidableRel F.Adj]

theorem six_min_degree_two (hc : SixCritical F) (v : V) :
    2 ≤ F.degree v := by
  obtain ⟨q,hq⟩ := hc.has_degree_six
  by_cases he : v=q
  · rw [he,hq]; decide
  have hp := (hc.connected v q).degree_pos_left he
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F.neighborFinset v).card by
    rw [F.card_neighborFinset_eq_degree]; exact hp)
  have h := (sixCritical_edgeMinimal hc).adj_degree_sum_ge ((F.mem_neighborFinset v w).mp hw)
  have hcap := hc.degree_le_six w
  omega

/-- The minimum-degree vertex forces a large full class by VAL. -/
theorem six_low_forces_full (hc : SixCritical F) (a : V) :
    8 ≤ F.degree a + (degreeVertices F 6).card := by
  classical
  have hF := sixCritical_edgeMinimal hc
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F.neighborFinset a).card by
    rw [F.card_neighborFinset_eq_degree]; have := six_min_degree_two hc a; omega)
  have e := (F.mem_neighborFinset a w).mp hw
  let S := (F.neighborFinset a).filter (fun v => F.degree v=6)
  have hS : 2 ≤ S.card := hF.two_full_neighbours_of_nonisolated hc.degree_le_six ⟨w,e⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨eq,hq6⟩ := mem_filter.mp hq
  have eq' := (F.mem_neighborFinset a q).mp eq
  let T := (F.neighborFinset q).filter (fun v => F.degree v=6 ∧ v≠a)
  have hT : 7 ≤ F.degree a + T.card := hF.vizing_adjacency hc.degree_le_six eq'.symm
  have hnot : q ∉ T := by simp [T]
  have hsub : insert q T ⊆ degreeVertices F 6 := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨mem_univ _,hq6⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  have h := card_le_card hsub
  rw [card_insert_of_notMem hnot] at h
  omega

/-- Actual low-degree deficits, including degrees two and three. -/
theorem six_excess_all_layers (hc : SixCritical F) :
    inducedExcess F 5 univ =
      ((degreeVertices F 6).card : ℤ) -
      ((degreeVertices F 4).card : ℤ) -
      2*((degreeVertices F 3).card : ℤ) -
      3*((degreeVertices F 2).card : ℤ) := by
  unfold inducedExcess
  simp only [neighboursIn_univ]
  have hr (v : V) : (F.degree v:ℤ)-5 =
      (if F.degree v=6 then (1:ℤ) else 0) -
      (if F.degree v=4 then (1:ℤ) else 0) -
      (if F.degree v=3 then (2:ℤ) else 0) -
      (if F.degree v=2 then (3:ℤ) else 0) := by
    have hl := six_min_degree_two hc v
    have hu := hc.degree_le_six v
    split <;> split <;> split <;> split <;> omega
  simp_rw [hr,sum_sub_distrib]
  rw [← sum_filter,← sum_filter,← sum_filter,← sum_filter]
  simp [degreeVertices]
  ring

/-- One low vertex, regardless of its degree, cannot obstruct LMZ. -/
theorem six_density_single_low (hc : SixCritical F)
    (a : V) (h : ∀ v, v ≠ a → 5 ≤ F.degree v) :
    3 ≤ 2*edgeCount F-5*vertexCount (V := V) := by
  classical
  let Q := degreeVertices F 6
  have hQ := six_low_forces_full hc a
  by_cases ha : F.degree a ≥ 5
  · apply six_density_min_five hc
    intro v
    by_cases e : v=a
    · subst v; exact ha
    · exact h v e
  have hsum : inducedExcess F 5 univ = (Q.card:ℤ) + (F.degree a:ℤ)-5 := by
    unfold inducedExcess
    simp only [neighboursIn_univ]
    have hr (v : V) : (F.degree v:ℤ)-5 =
        (if F.degree v=6 then (1:ℤ) else 0) +
        (if v=a then (F.degree a:ℤ)-5 else 0) := by
      have hu := hc.degree_le_six v
      by_cases e : v=a
      · subst v
        simp [show F.degree a ≠ 6 by omega]
      · have hl := h v e
        simp only [if_neg e,add_zero]
        split <;> omega
    calc
      _ = ∑ v : V, ((if F.degree v=6 then (1:ℤ) else 0) +
          (if v=a then (F.degree a:ℤ)-5 else 0)) := sum_congr rfl (fun v _ => hr v)
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp [Q,degreeVertices,add_sub_assoc]
  rw [← inducedExcess_univ_eq_twice_edges_sub,hsum]
  change 8 ≤ F.degree a + Q.card at hQ
  omega

/-- A degree-two vertex has two full neighbours, and every such
neighbour has no other nonfull neighbour. -/
theorem six_two_private (hc : SixCritical F) {a q : V}
    (ha : F.degree a=2) (e : F.Adj q a) :
    F.degree q=6 ∧ ∀ w, F.Adj q w → w≠a → F.degree w=6 := by
  classical
  have hF := sixCritical_edgeMinimal hc
  have hd := hF.adj_degree_sum_ge e
  have hcap := hc.degree_le_six q
  have hq : F.degree q=6 := by omega
  let T := (F.neighborFinset q).filter (fun v => F.degree v=6 ∧ v≠a)
  have hT : 7 ≤ F.degree a+T.card := hF.vizing_adjacency hc.degree_le_six e
  have hsub : T ⊆ (F.neighborFinset q).erase a := by
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).1⟩
  have he := (F.mem_neighborFinset q a).mpr e
  have hcard : ((F.neighborFinset q).erase a).card=5 := by
    rw [card_erase_of_mem he,F.card_neighborFinset_eq_degree,hq]
  have hEq := eq_of_subset_of_card_le hsub (by omega)
  refine ⟨hq,fun w ew hwa => ?_⟩
  have hw : w ∈ T := hEq.symm ▸ mem_erase.mpr ⟨hwa,(F.mem_neighborFinset q w).mpr ew⟩
  exact (mem_filter.mp hw).2.1

end Main7A2.Collab
#print axioms Main7A2.Collab.six_min_degree_two
#print axioms Main7A2.Collab.six_low_forces_full
#print axioms Main7A2.Collab.six_excess_all_layers
#print axioms Main7A2.Collab.six_density_single_low
#print axioms Main7A2.Collab.six_two_private
