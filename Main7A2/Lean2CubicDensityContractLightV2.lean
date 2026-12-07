import Main7A2.Lean2CubicDensityAssemblyAudit

/-! Lightweight theorem with the exact quantified contract consumed
by CrossGroupDensity.CubicResidual, expressed through the already
verified definitionally identical physical degree layers. -/
open Main7 Finset
noncomputable section
namespace Main7A2.Lean2DensityAdapter
universe u

theorem cubic_density_residual_proved
    (W : Type u) [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hc : SixCritical H)
    (_horder : Fintype.card W≤18)
    (_hfull : (Main7A2.Lean2Equality.Physical.layer H 6).card≤10)
    (h2 : (Main7A2.Lean2Equality.Physical.layer H 2).card=0)
    (h3 : 0<(Main7A2.Lean2Equality.Physical.layer H 3).card)
    (hbad : 2*edgeCount H-5*vertexCount (V:=W)≤2) : False := by
  have hd := Main7A2.Lean2Equality.Physical.six_density_zero_two_positive_three
    (G := H) hc h2 h3
  omega

end Main7A2.Lean2DensityAdapter
#print axioms Main7A2.Lean2DensityAdapter.cubic_density_residual_proved
