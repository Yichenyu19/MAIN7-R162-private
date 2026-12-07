import Main7A2.R84CEightFullClosed
open Main7 Finset Main7A2.AuditParity
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The only remaining bad density profile with two degree-two
owners: one cubic, no quartics, and ten full vertices. -/
theorem two_two_bad_unique_cubic (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    (degreeClass G 3).card=1 ∧ (degreeClass G 4).card=0 ∧ (degreeClass G 6).card=10 := by
  obtain ⟨h4,h | h⟩ := two_two_bad_profiles hc h2 hQ hbad
  · exact False.elim (eight_full_impossible hc h2 h.2 h.1 h4)
  · exact ⟨h.1,h4,h.2⟩

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_two_bad_unique_cubic
