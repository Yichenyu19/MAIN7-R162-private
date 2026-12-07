import Main7A2.R53CSmallEvenMatching
open Finset Main7
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace Main7A2
variable {V : Type*} [Fintype V] [dV : DecidableEq V] {G : SimpleGraph V} [dG : DecidableRel G.Adj]

/-- A2 minimum-degree-five matching gate, small even-order clause. -/
theorem r53c_small_even_perfect_matching (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hn : Fintype.card V ≤ 14) (heven : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have hV : dV = Classical.decEq V := Subsingleton.elim _ _
  have hG : dG = Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dV
  subst dG
  by_contra hno
  obtain ⟨Z₀,Z,P,hodd,hgap⟩ := Main7.TuttePartition.exists_odd_of_no_perfectMatching G hno
  exact r53c_small_even_partition_impossible P hc hmin hn heven hodd hgap

end Main7A2
#print axioms Main7A2.r53c_small_even_perfect_matching
