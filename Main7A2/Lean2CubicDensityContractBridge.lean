import Main7A2.AuditPureCubicCounting
import Main7A2.Lean2CubicDensityContractLightV2

open Main7 Finset
noncomputable section
namespace Main7A2.Lean2DensityAdapter
universe u

theorem physical_layer_eq_degreeClass
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Nat) :
    Main7A2.Lean2Equality.Physical.layer G d =
      Main7A2.AuditParity.degreeClass G d := rfl

/-- Exact A2 degreeClass-shaped cubic residual contract, ready to be
passed to CrossGroupDensity.CubicResidual once its legacy gateway
import closure is available. -/
theorem cubic_density_residual_exact
    (W : Type u) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : SixCritical H)
    (horder : Fintype.card W≤18)
    (hfull : (Main7A2.AuditParity.degreeClass H 6).card≤10)
    (h2 : (Main7A2.AuditParity.degreeClass H 2).card=0)
    (h3 : 0<(Main7A2.AuditParity.degreeClass H 3).card)
    (hbad : 2*edgeCount H-5*vertexCount (V:=W)≤2) : False := by
  exact cubic_density_residual_proved W H hc horder
    (by simpa [physical_layer_eq_degreeClass] using hfull)
    (by simpa [physical_layer_eq_degreeClass] using h2)
    (by simpa [physical_layer_eq_degreeClass] using h3) hbad

end Main7A2.Lean2DensityAdapter
#print axioms Main7A2.Lean2DensityAdapter.physical_layer_eq_degreeClass
#print axioms Main7A2.Lean2DensityAdapter.cubic_density_residual_exact
