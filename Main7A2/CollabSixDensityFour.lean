import Main7A2.CollabSixDensityMinFive
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} [DecidableRel F.Adj]

/-- With minimum degree four the six-density excess is exactly
the number of full vertices minus the number of quartics. -/
theorem six_excess_four_five_six (hc : SixCritical F)
    (hmin : ∀ v, 4 ≤ F.degree v) :
    inducedExcess F 5 univ =
      ((degreeVertices F 6).card : ℤ) - ((degreeVertices F 4).card : ℤ) := by
  unfold inducedExcess
  simp only [neighboursIn_univ]
  have hr (v : V) : (F.degree v:ℤ)-5 =
      (if F.degree v=6 then (1:ℤ) else 0) -
      (if F.degree v=4 then (1:ℤ) else 0) := by
    have hl := hmin v
    have hu := hc.degree_le_six v
    split <;> split <;> omega
  simp_rw [hr]
  rw [sum_sub_distrib,← sum_filter,← sum_filter]
  simp [degreeVertices]

/-- A single quartic already forces at least four full vertices,
using only VAL; no privacy or path lemma is assumed. -/
theorem six_four_forces_four_full (hc : SixCritical F)
    {a : V} (ha : F.degree a=4) : 4 ≤ (degreeVertices F 6).card := by
  classical
  have hF := sixCritical_edgeMinimal hc
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (F.neighborFinset a).card by
    rw [F.card_neighborFinset_eq_degree,ha]; decide)
  have e := (F.mem_neighborFinset a w).mp hw
  let S := (F.neighborFinset a).filter (fun v => F.degree v=6)
  have hS : 2 ≤ S.card := hF.two_full_neighbours_of_nonisolated hc.degree_le_six ⟨w,e⟩
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨eq,hq6⟩ := mem_filter.mp hq
  have eq' := (F.mem_neighborFinset a q).mp eq
  let T := (F.neighborFinset q).filter (fun v => F.degree v=6 ∧ v≠a)
  have hT : 3 ≤ T.card := by
    have hv := hF.vizing_adjacency hc.degree_le_six eq'.symm
    change 7 ≤ F.degree a + T.card at hv
    omega
  have hnot : q ∉ T := by simp [T]
  have hsub : insert q T ⊆ degreeVertices F 6 := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_filter.mpr ⟨mem_univ _,hq6⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩
  have h := card_le_card hsub
  rw [card_insert_of_notMem hnot] at h
  omega

/-- Complete unconditional min-four branch for at most one quartic. -/
theorem six_density_at_most_one_four (hc : SixCritical F)
    (hmin : ∀ v, 4 ≤ F.degree v) (ha : (degreeVertices F 4).card ≤ 1) :
    3 ≤ 2*edgeCount F-5*vertexCount (V := V) := by
  classical
  by_cases h0 : (degreeVertices F 4).card=0
  · apply six_density_min_five hc
    intro v
    have hl := hmin v
    by_contra hn
    have h4 : F.degree v=4 := by omega
    have hp := card_pos.mpr (show (degreeVertices F 4).Nonempty from
      ⟨v,mem_filter.mpr ⟨mem_univ _,h4⟩⟩)
    omega
  · obtain ⟨a,ha'⟩ := card_pos.mp (show 0<(degreeVertices F 4).card by omega)
    have hq := six_four_forces_four_full hc (mem_filter.mp ha').2
    rw [← inducedExcess_univ_eq_twice_edges_sub,six_excess_four_five_six hc hmin]
    omega

/-- Reuse the existing R5 receipt theorem. At odd order the
weak bound two is automatically strengthened to the LMZ bound three. -/
theorem six_density_odd_min_four (hc : SixCritical F)
    (hmin : ∀ v, 4 ≤ F.degree v)
    (hp : SixDensityR5.FourVertexPrivacy F)
    (hodd : Odd (Fintype.card V)) :
    3 ≤ 2*edgeCount F-5*vertexCount (V := V) := by
  have h := SixDensityR5.two_le_excess_of_min_four F
    (sixCritical_edgeMinimal hc) hc.degree_le_six hmin hp
  rw [inducedExcess_univ_eq_twice_edges_sub] at h
  obtain ⟨k,hk⟩ := hodd
  unfold vertexCount at h ⊢
  omega

/-- Under the R5 privacy input every remaining min-four counterexample
has even order, excess exactly two, and two to four quartics. -/
theorem six_density_four_residue (hc : SixCritical F)
    (hmin : ∀ v, 4 ≤ F.degree v)
    (hp : SixDensityR5.FourVertexPrivacy F)
    (hbad : 2*edgeCount F-5*vertexCount (V := V) < 3) :
    Even (Fintype.card V) ∧ inducedExcess F 5 univ=2 ∧
      2 ≤ (degreeVertices F 4).card ∧ (degreeVertices F 4).card≤4 ∧
      (degreeVertices F 6).card=(degreeVertices F 4).card+2 := by
  have h := SixDensityR5.two_le_excess_of_min_four F
    (sixCritical_edgeMinimal hc) hc.degree_le_six hmin hp
  have ha := SixDensityR5.four_count_le_twice_excess F
    (sixCritical_edgeMinimal hc) hc.degree_le_six hmin hp
  have he := six_excess_four_five_six hc hmin
  have heq : inducedExcess F 5 univ=2 := by
    rw [← inducedExcess_univ_eq_twice_edges_sub] at hbad
    omega
  have hamin : 2 ≤ (degreeVertices F 4).card := by
    by_contra hn
    have hh := six_density_at_most_one_four hc hmin (by omega)
    omega
  have hn : Even (Fintype.card V) := by
    by_contra hn
    exact (not_lt_of_ge (six_density_odd_min_four hc hmin hp
      (Nat.not_even_iff_odd.mp hn))) hbad
  exact ⟨hn,heq,hamin,by omega,by omega⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.six_four_forces_four_full
#print axioms Main7A2.Collab.six_density_at_most_one_four
#print axioms Main7A2.Collab.six_density_odd_min_four
#print axioms Main7A2.Collab.six_density_four_residue
