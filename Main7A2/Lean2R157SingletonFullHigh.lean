import Main7A2.Lean0R147FullHighReduction
import Main7A2.Lean0R143BoundedDensityAdapter
import Main7A2.Lean0R155ResidualLight

open Finset Main7 Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R157
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact R145 package 10. The R155 root selection removes the old
shared-quartic-row premise. No additional graph or density hypotheses. -/
theorem singleton_full_high_closed (hc : SevenCritical G) (hS : defectSum G≤2)
    (x : V) (dx : G.degree x=5)
    (hfive : ∀ v, G.degree v=5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q=7) : False := by
  classical
  obtain ⟨hk,hw⟩ := Main7A2.Lean0R147.singleton_full_high_only_residual hc hS x dx hfive hxfull
  obtain ⟨_,hmin,_,_,_,_,_,_⟩ := Main7A2.Lean0R147.singleton_full_high_profile hc hS x dx hfive hxfull
  have hex := r51c_excess_two G hc hS
  have hcap (q : V) (dq : G.degree q=7) :
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2 := by
    have hEq : (univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)=lowHits G q := by
      ext v
      simp [lowHits,and_comm]
    rw [hEq]
    by_cases h4 : ∃ a, G.degree a=4 ∧ G.Adj a q
    · obtain ⟨a,da,e⟩ := h4
      exact r95_quartic_Q3_closed hc hS da ((mem_fullNeighbours G a q).2 ⟨e,dq⟩)
    · have hs : lowHits G q⊆{x} := by
        intro v hv
        obtain ⟨e,dv⟩ := (mem_lowHits G q v).1 hv
        have hlow := hmin v
        have h5 : G.degree v=5 := by
          by_contra hn
          exact h4 ⟨v,by omega,e.symm⟩
        exact mem_singleton.mpr (hfive v h5)
      exact (card_le_card hs).trans (by simp)
  exact Main7A2.Lean0R155.zero_six_residual_of_column_cap Main7A2.Lean0R143.bounded_density
    hc hex x dx hfive hmin hk hw hxfull hcap

end Main7A2.Lean2R157
#print axioms Main7A2.Lean2R157.singleton_full_high_closed
