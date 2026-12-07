import Main7A2.AuditR83R66CriticalSupport
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {J : G.Subgraph}
variable [DecidableRel (G.deleteEdges J.edgeSet).Adj]

/-- A perfect matching shifts the two relevant degree classes
exactly, on the original physical vertex set. -/
theorem full_class_delete (hJ : J.IsPerfectMatching) :
    Q (G.deleteEdges J.edgeSet) = univ.filter (fun v => G.degree v = 7) := by
  ext v
  simp only [Q,mem_filter,mem_univ,true_and]
  have h := degree_deletePerfectMatching hJ v
  omega

theorem debtor_class_delete (hJ : J.IsPerfectMatching) :
    (univ.filter (fun v => (G.deleteEdges J.edgeSet).degree v = 4)) =
      univ.filter (fun v => G.degree v = 5) := by
  ext v
  simp only [mem_filter,mem_univ,true_and]
  have h := degree_deletePerfectMatching hJ v
  omega

/-- Exact loss of at most one neighbour in any specified set. -/
theorem retained_count_bounds (hJ : J.IsPerfectMatching) (A : Finset V) (v : V) :
    neighboursIn G A v - 1 ≤ neighboursIn (G.deleteEdges J.edgeSet) A v ∧
      neighboursIn (G.deleteEdges J.edgeSet) A v ≤ neighboursIn G A v := by
  classical
  obtain ⟨w,e,_⟩ := (SimpleGraph.Subgraph.isPerfectMatching_iff.mp hJ) v
  have he : A.filter ((G.deleteEdges J.edgeSet).Adj v) = (A.filter (G.Adj v)).erase w := by
    ext u
    simp only [mem_filter,mem_erase,SimpleGraph.deleteEdges_adj,SimpleGraph.Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hu,ev,hno⟩
      exact ⟨fun h => hno (h.symm ▸ e),hu,ev⟩
    · rintro ⟨hne,hu,ev⟩
      exact ⟨hu,ev,fun ej => hne (hJ.1.eq_of_adj_left ej e)⟩
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card,he]
  by_cases hw : w ∈ A.filter (G.Adj v)
  · have h := card_erase_add_one hw
    omega
  · rw [erase_eq_of_notMem hw]
    omega

/-- Independent and paired owner cases use the same actual
perfect-matching terminal. The retained leg and row hypotheses
are stated directly on G minus J, using the original degree classes. -/
theorem no_sevenCritical_perfect_rows (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (hS : defectSum G ≤ 2)
    (hJ : J.IsPerfectMatching) (density : KernelDensity V)
    (r : ℕ) (hr : 0 < r)
    (hleg : ∀ v, G.degree v = 5 →
      (r:ℤ) ≤ neighboursIn (G.deleteEdges J.edgeSet) (univ.filter (fun w => G.degree w = 7)) v)
    (hrow : ∀ v, G.degree v = 7 →
      neighboursIn (G.deleteEdges J.edgeSet) (univ.filter (fun w => G.degree w = 5)) v ≤ (r:ℤ)) :
    False := by
  classical
  let H := G.deleteEdges J.edgeSet
  have hdeg (v : V) : 4 ≤ H.degree v ∧ H.degree v ≤ 6 := by
    have hd := degree_deletePerfectMatching hJ v
    have hl := hmin v
    have hu := hc.max_degree_le v
    change H.degree v + 1 = G.degree v at hd
    omega
  have hQ : Q H = univ.filter (fun v => G.degree v = 7) := full_class_delete hJ
  have hA : (univ.filter (fun v => H.degree v = 4)) = univ.filter (fun v => G.degree v = 5) :=
    debtor_class_delete hJ
  have hC : Capacity H := capacity_of_rows H r hr hdeg
    (by
      intro v hv
      have hd := degree_deletePerfectMatching hJ v
      change H.degree v + 1 = G.degree v at hd
      rw [hQ]
      exact hleg v (by omega))
    (by
      intro v hv
      rw [hQ] at hv
      rw [hA]
      exact hrow v (mem_filter.mp hv).2)
  have hex : inducedExcess H 5 univ < 3 :=
    (inducedExcess_deletePerfectMatching_eq_defect hJ).trans_lt (by omega)
  obtain ⟨φ⟩ := colourable_below_three H density (fun v => (hdeg v).2) hC hex
  exact hc.no_seven_colour ⟨φ.restoreMatching hJ.1⟩

/-- R66's independent branch: each five-owner has five full
neighbours and a full vertex sees at most four five-owners.
Deleting any perfect matching preserves at least four legs. -/
theorem no_sevenCritical_independent_rows (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (hS : defectSum G ≤ 2)
    (hJ : J.IsPerfectMatching) (density : KernelDensity V)
    (hleg : ∀ v, G.degree v = 5 →
      5 ≤ neighboursIn G (univ.filter (fun w => G.degree w = 7)) v)
    (hrow : ∀ v, G.degree v = 7 →
      neighboursIn G (univ.filter (fun w => G.degree w = 5)) v ≤ 4) : False := by
  apply no_sevenCritical_perfect_rows hc hmin hS hJ density 4 (by decide)
  · intro v hv
    have hl := hleg v hv
    have h := (retained_count_bounds hJ (univ.filter (fun w => G.degree w = 7)) v).1
    norm_num
    omega
  · intro v hv
    exact (retained_count_bounds hJ (univ.filter (fun w => G.degree w = 5)) v).2.trans (hrow v hv)

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.full_class_delete
#print axioms Main7A2.SixSupport.debtor_class_delete
#print axioms Main7A2.SixSupport.retained_count_bounds
#print axioms Main7A2.SixSupport.no_sevenCritical_perfect_rows
#print axioms Main7A2.SixSupport.no_sevenCritical_independent_rows
