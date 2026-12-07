import Main7A2.CollabMinFourResidualTenClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Collab
open SixDensityLocal
universe u

/-- The exact interface requested by the shared CrossGroupDensityGateway.
No residual mathematical hypothesis is assumed. -/
theorem minFourResidual_proved : CrossGroupDensity.MinFourResidual.{u} := by
  intro W _ _ H _ hc hmin h5 hp
  rcases hp with ⟨h4,h6,hn⟩|⟨h4,h6,_⟩
  · exact residual_eight_impossible hc hmin h4 h5 h6 hn
  · exact residual_ten_impossible hc hmin h4 h5 h6

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All finite simple six-critical graphs of minimum degree at least four
satisfy the LMZ density bound. No order or full-population bound is needed. -/
theorem six_density_min_four_unconditional (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v) :
    3≤2*edgeCount G-5*vertexCount (V:=V) := by
  by_contra hn
  have hb : 2*edgeCount G-5*vertexCount (V:=V)≤2 := by omega
  obtain ⟨h5,hp⟩ := CrossGroupDensity.min_four_profiles hc hmin hb
  exact minFourResidual_proved V G hc hmin h5 hp

end Main7A2.Collab
#print axioms Main7A2.Collab.minFourResidual_proved
#print axioms Main7A2.Collab.six_density_min_four_unconditional
