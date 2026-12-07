import Main7A2.R56CSaturatedTwinClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The physical saturated K4,5 obstruction is impossible in any
seven-critical graph. No excess or minimum-degree premise. -/
theorem r56c_no_K45 (hc : SevenCritical G)
    (X : Finset V) (hX : X ⊆ degreeClass G 5)
    (Y : Finset V) (hY : Y ⊆ degreeClass G 7)
    (h4 : X.card = 4) (h5 : Y.card = 5) :
    ¬ (∀ a ∈ X, ∀ q ∈ Y, G.Adj a q) := by
  intro hAdj
  obtain ⟨x,y,a,b,q,R,hxy,hind,hy5,hx,hy,hAll⟩ :=
    r55c_K45_saturated_entry hX hY h4 h5 hAdj
  exact r56c_saturated_twin_exclusion hc R hxy hind hy5 hx hy
    (fun v hv => (mem_degreeClass G v 7).1 (hY hv)) hAll

/-- A2's independent min-five, no-six branch has an actual perfect
matching, with the former saturated-incidence premise discharged. -/
theorem r56c_independent_five_matching (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  r54c_independent_five_matching_of_no_common_five hc hS hmin h6 hind
    (r56c_no_K45 hc)

end Main7A2
#print axioms Main7A2.r56c_no_K45
#print axioms Main7A2.r56c_independent_five_matching
