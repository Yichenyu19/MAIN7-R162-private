import Main7A2.AuditR65ZeroFiveSignatures
import Main7A2.R40CFourCentreTerminal
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r65_zero_owner_incidence_bounds (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {y : V} (hy : G.degree y = 5) :
    2 ≤ (CNeighbours G y).card + (PNeighbours G y).card ∧
    (CNeighbours G y).card + (PNeighbours G y).card ≤ 4 := by
  have h := r65_two_clean_zero_signatures hc hS hz he hy
  dsimp only at h
  omega

/-- The last four-centre double-P terminal has only two or three
physical five vertices, not an unbounded ordinary five population. -/
theorem r65_double_P_five_card (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (hk : (clmzC G).card = 4) (hp : (ActualFiveReceivers G).card = 2) :
    2 ≤ (FiveVertices G).card ∧ (FiveVertices G).card ≤ 3 := by
  classical
  have h5 := all_C5_low_excess hc hS
  have hC := five_owner_incidence_sum (G := G) (clmzC G)
    (fun w hw => C5_unique_five_owner hc h5 hw)
  have hP := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  change (∑ v ∈ FiveVertices G, ((CNeighbours G v).card:ℚ)) = _ at hC
  change (∑ v ∈ FiveVertices G, ((PNeighbours G v).card:ℚ)) = _ at hP
  rw [hk] at hC
  rw [hp] at hP
  have hl : (∑ v ∈ FiveVertices G, (2:ℚ)) ≤
      ∑ v ∈ FiveVertices G, (((CNeighbours G v).card:ℚ)+(PNeighbours G v).card) := by
    apply sum_le_sum
    intro v hv
    exact_mod_cast (r65_zero_owner_incidence_bounds hc hS hz (by omega) (mem_filter.mp hv).2).1
  have hu : (∑ v ∈ FiveVertices G, (((CNeighbours G v).card:ℚ)+(PNeighbours G v).card)) ≤
      ∑ v ∈ FiveVertices G, (4:ℚ) := by
    apply sum_le_sum
    intro v hv
    exact_mod_cast (r65_zero_owner_incidence_bounds hc hS hz (by omega) (mem_filter.mp hv).2).2
  rw [sum_add_distrib,hC,hP] at hl hu
  simp only [sum_const,nsmul_eq_mul] at hl hu
  norm_num at hl hu
  have h1 : (1:ℚ) < (FiveVertices G).card := by linarith
  have h2 : ((FiveVertices G).card:ℚ) ≤ 3 := by linarith
  exact ⟨by exact_mod_cast (show (1:ℚ) < (FiveVertices G).card from h1),by exact_mod_cast h2⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r65_zero_owner_incidence_bounds
#print axioms Main7A2.AuditSpecial.r65_double_P_five_card
