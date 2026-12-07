import Main7A2.AuditR83R66PerfectRows
import Main7A2.R56CIndependentHallClosed
open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the independent, no-six branch every actual five-neighbour
is full. The original owner leg count is exactly five. -/
theorem independent_full_legs (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    {v : V} (hv : G.degree v = 5) :
    neighboursIn G (univ.filter (fun w => G.degree w = 7)) v = 5 := by
  classical
  rw [r35c_neighboursIn_card]
  have he : (univ.filter (fun w => G.degree w = 7)).filter (G.Adj v) =
      G.neighborFinset v := by
    ext w
    simp only [mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    constructor
    · exact And.right
    · intro e
      have h := hc.max_degree_le w
      have hm := hmin w
      have hne : G.degree w ≠ 5 := fun h5 => hind v w hv h5 e
      have hn6 : G.degree w ≠ 6 := h6 w
      have hw7 : G.degree w = 7 := by omega
      exact ⟨hw7,e⟩
  rw [he,SimpleGraph.card_neighborFinset_eq_degree,hv]
  norm_num

/-- Main group's actual perfect matching theorem now enters the
support-capacity terminal. Only the original row cap and density
remain as mathematical inputs in this independent no-six branch. -/
theorem independent_no_six_terminal (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (hrow : ∀ v, G.degree v = 7 →
      neighboursIn G (univ.filter (fun w => G.degree w = 5)) v ≤ 4)
    (density : KernelDensity V) : False := by
  classical
  obtain ⟨J,hJ⟩ := r56c_independent_five_matching hc hS hmin h6 hind
  letI : DecidableRel (G.deleteEdges J.edgeSet).Adj := Classical.decRel _
  exact no_sevenCritical_independent_rows hc hmin hS hJ density
    (fun v hv => (independent_full_legs hc hmin h6 hind hv).symm.le) hrow

/-- The paired branch needs only three original full legs per
owner and at most two owner neighbours per full row. Even losing
one leg at each owner leaves enough integral support. -/
theorem paired_rows_terminal {J : G.Subgraph}
    [DecidableRel (G.deleteEdges J.edgeSet).Adj]
    (hc : SevenCritical G) (hmin : ∀ v, 5 ≤ G.degree v) (hS : defectSum G ≤ 2)
    (hJ : J.IsPerfectMatching) (density : KernelDensity V)
    (hleg : ∀ v, G.degree v = 5 →
      3 ≤ neighboursIn G (univ.filter (fun w => G.degree w = 7)) v)
    (hrow : ∀ v, G.degree v = 7 →
      neighboursIn G (univ.filter (fun w => G.degree w = 5)) v ≤ 2) : False := by
  apply no_sevenCritical_perfect_rows hc hmin hS hJ density 2 (by decide)
  · intro v hv
    have h := (retained_count_bounds hJ (univ.filter (fun w => G.degree w = 7)) v).1
    have hh := hleg v hv
    norm_num
    omega
  · intro v hv
    exact (retained_count_bounds hJ (univ.filter (fun w => G.degree w = 5)) v).2.trans (hrow v hv)

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.independent_full_legs
#print axioms Main7A2.SixSupport.independent_no_six_terminal
#print axioms Main7A2.SixSupport.paired_rows_terminal
