import Main7A2.R67COddPartition
import Main7A2.AuditR83R66MinFiveTerminals
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open AuditSpecial SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A2 min-five dichotomy: the independent no-six branch is impossible
with the explicit published six-critical density contract. The row cap
is discharged by VAL, not supplied as an extra hypothesis. -/
theorem independent_no_six_closed (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (density : KernelDensity V) : False := by
  apply independent_no_six_terminal hc hS hmin h6 hind _ density
  intro v _
  exact r67c_five_load_le_four hc v

/-- Combine the C branch dichotomy and audit matching/density terminal.
No order above fourteen remains under the two explicit inputs. -/
theorem min_five_order_le_fourteen (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) (density : KernelDensity V) :
    Fintype.card V ≤ 14 := by
  rcases r66c_min_five_dichotomy hc hS hmin hgood with h | ⟨hw,hind⟩
  · exact h
  · exfalso
    apply independent_no_six_closed hc hS hmin _ hind density
    intro v hv
    have hm := (mem_degreeClass G v 6).2 hv
    have hp := card_pos.mpr ⟨v,hm⟩
    omega

end Main7A2.Collab
#print axioms Main7A2.Collab.independent_no_six_closed
#print axioms Main7A2.Collab.min_five_order_le_fourteen
