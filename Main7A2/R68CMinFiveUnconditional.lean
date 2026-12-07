import Main7A2.R68CNearSevenClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The minimum-five dichotomy now has no external good-neighbour premise. -/
theorem r68c_min_five_dichotomy (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v) :
    Fintype.card V ≤ 14 ∨
      ((degreeClass G 6).card=0 ∧ ∀ x y, G.degree x=5 → G.degree y=5 → ¬ G.Adj x y) :=
  r66c_min_five_dichotomy hc hS hmin (r68c_nearGoodFiveFive_proved hc)

theorem r68c_min_five_even_matching (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (heven : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching :=
  r65c_min_five_even_matching hc hS hmin (r68c_nearGoodFiveFive_proved hc) heven

theorem r68c_min_five_odd_order_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : ¬ Even (Fintype.card V)) : Fintype.card V ≤ 13 :=
  r66c_min_five_odd_order_bound hc hS hmin (r68c_nearGoodFiveFive_proved hc) hodd

theorem r68c_min_five_odd_factor_critical (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hodd : Odd (Fintype.card V)) (v : V) :
    ∃ M : (G.induce {w : V | w ≠ v}).Subgraph, M.IsPerfectMatching := by
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  exact r67c_small_odd_factor_critical hc hmin hn hodd v

theorem r68c_five_induced_matching (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) {x y z : V}
    (hx : G.degree x=5) (hy : G.degree y=5) (hz : G.degree z=5)
    (ex : G.Adj y x) (ez : G.Adj y z) : x=z :=
  r63c_five_induced_matching hc hS hmin (r68c_nearGoodFiveFive_proved hc) hx hy hz ex ez

end Main7A2
#print axioms Main7A2.r68c_min_five_dichotomy
#print axioms Main7A2.r68c_min_five_even_matching
#print axioms Main7A2.r68c_min_five_odd_order_bound
#print axioms Main7A2.r68c_min_five_odd_factor_critical
#print axioms Main7A2.r68c_five_induced_matching
