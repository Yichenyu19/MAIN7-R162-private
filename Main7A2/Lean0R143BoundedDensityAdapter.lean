import Main7A2.Lean0R140DensityAudit
import Main7A2.Lean2R143BoundedKernelLight

/-! The R78C six-critical density theorem is definitionally the exact
bounded-density premise of the R143 light kernel migration. -/

namespace Main7A2.Lean0R143

theorem bounded_density :
    Main7A2.Lean2R143.KernelLight.BoundedDensity := by
  exact Main7A2.Lean0R140.density_verified

end Main7A2.Lean0R143

#print axioms Main7A2.Lean0R143.bounded_density
