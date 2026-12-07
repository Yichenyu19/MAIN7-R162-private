import Main7A2.R62CPhysicalFrequencyRepair
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Unlike R55C, only the specified second shared support needs to
be saturated. Normalize the original root before reading either palette. -/
theorem r62c_specific_saturated_pair (hc : SevenCritical G)
    {q r x y a b : V} (R : FiveSaturation G q x y a b)
    (S : FiveSaturation G r x y a b) (hrq : r ≠ q) :
    ∃ (φ : ProperEdgeColouring (FanRoot G q x) 7)
      (f : (FanRoot G q x).Adj x r)
      (g : (FanRoot G q x).Adj r y),
      φ.Missing q (φ.colour f) ∧
      φ.colour R.legA ∈ commonPresent φ ∧
      φ.colour g ∈ commonPresent φ ∧
      φ.colour R.legA ≠ φ.colour g := by
  classical
  obtain ⟨ρ⟩ := hc.edge_deletion_seven_colour R.edge
  let f : (FanRoot G q x).Adj x r :=
    (fanRoot_adj_of_ne S.edge hrq S.edge.ne).symm
  let g : (FanRoot G q x).Adj r y :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp S.legA).1 hrq S.edge.ne
  obtain ⟨φ,hβ⟩ := R.prepare_any_stem hc ρ f
  exact ⟨φ,f,g,hβ,r55c_two_saturated_stems_common hc R S φ f hβ g⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_specific_saturated_pair
