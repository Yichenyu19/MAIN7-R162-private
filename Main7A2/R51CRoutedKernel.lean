import Main7A2.R51CRoutedCharge
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.RoutedCharge
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

theorem r51c_univ_excess (k : ℤ) :
    inducedExcess H k univ = 2*edgeCount H - k*vertexCount (V := V) := by
  unfold inducedExcess
  simp only [neighboursIn_univ,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
  have h : (∑ v : V, (H.degree v:ℤ)) = 2*edgeCount H := by
    unfold edgeCount
    exact_mod_cast H.sum_degrees_eq_twice_card_edges
  rw [h]
  unfold vertexCount
  ring

/-- The actual subgraph may omit induced edges: this only decreases
its excess. P denotes vertices already certified to survive. -/
theorem r51c_protected_kernel_excess_le (k : ℤ) (f : V → V → ℚ)
    (anti : ∀ v w, f v w = -f w v)
    (cap : ∀ v w, -f v w ≤ (if H.Adj v w then (1:ℚ) else 0))
    {P U : Finset V} (hPU : Disjoint P U)
    (paid : ∀ v ∉ P, 0 ≤ remainder H k f v)
    (E : Finset (Sym2 (↥(↑(univ \ U : Finset V) : Set V))))
    (hE : E ⊆ (H.induce (↑(univ \ U : Finset V) : Set V)).edgeFinset) :
    2*(E.card:ℤ) - k*((univ \ U : Finset V).card:ℤ) ≤
      2*edgeCount H - k*vertexCount (V := V) := by
  have he := r51c_protected_induced_excess_le H k f anti cap hPU paid
  rw [r51c_univ_excess,inducedExcess_eq_twice_edges_sub] at he
  have hc := card_le_card hE
  omega

end Main7A2.RoutedCharge
#print axioms Main7A2.RoutedCharge.r51c_univ_excess
#print axioms Main7A2.RoutedCharge.r51c_protected_kernel_excess_le
