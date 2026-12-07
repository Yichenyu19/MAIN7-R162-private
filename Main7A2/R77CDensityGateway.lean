import Main7A2.R76CMinFiveTerminal
import Main7A2.CollabMinFiveLargeOrder
import Main7A2.AuditR97OrdinaryExactBudget
import Main7A2.AuditR97DoubleQuarticBound
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Only a single actual-kernel density interface is needed
for the entire minimum-five branch. -/
theorem r77c_min_five_single_density (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (density : SixSupport.KernelDensity V) : False := by
  classical
  rcases r68c_min_five_dichotomy hc hS hmin with hn | ⟨hw,hind⟩
  · by_cases he : Even (Fintype.card V)
    · exact r70c_small_even_impossible hc hS hmin hn he density
    · exact r76c_min_five_odd_impossible hc hS hmin (Nat.not_even_iff_odd.mp he) density
  · apply Collab.independent_no_six_closed hc hS hmin _ hind density
    intro v hv
    have hm := (mem_degreeClass G v 6).2 hv
    have hp := card_pos.mpr (show (degreeClass G 6).Nonempty from ⟨v,hm⟩)
    omega

/-- Size of the original host, and of its possible full class,
before any invocation of six-critical density. -/
theorem r77c_min_five_density_range (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v) :
    Fintype.card V ≤ 18 ∧ (degreeClass G 7).card ≤ 10 := by
  have ho := r57c_min_five_order hc hS hmin
  have hq := r72c_full_class_count hc hS hmin
  rcases r68c_min_five_dichotomy hc hS hmin with hn | ⟨hw,hind⟩
  · omega
  · have ha := r57c_independent_five_count hc hS hind
    omega

/-- A density theorem on the actual support of an obstruction,
restricted to original host order at most eighteen, is sufficient. -/
theorem r77c_min_five_bounded_density (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (density : Fintype.card V ≤ 18 → SixSupport.KernelDensity V) : False :=
  r77c_min_five_single_density hc hS hmin
    (density (r77c_min_five_density_range hc hS hmin).1)

/-- Exact remaining MAIN7 gate: the mixed low-degree branch,
and the single density interface. This is not an unconditional
MAIN7 statement; the unresolved assumptions are explicit. -/
theorem r77c_main7_of_density_and_widecore (hc : SevenCritical G)
    (density : Fintype.card V ≤ 18 → SixSupport.KernelDensity V)
    (widecore : defectSum G ≤ 2 → (∃ v, G.degree v < 5) → False) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  by_contra hn
  have hbad : edgeCount G < 3 * vertexCount (V := V) + 2 := by omega
  have hh := defect_lt_four_of_counterexample G hbad
  obtain ⟨t,ht⟩ := defectSum_even G
  have hS : defectSum G ≤ 2 := by omega
  by_cases hmin : ∀ v, 5 ≤ G.degree v
  · exact r77c_min_five_bounded_density hc hS hmin density
  · push Not at hmin
    exact widecore hS hmin

end Main7A2
#print axioms Main7A2.r77c_min_five_single_density
#print axioms Main7A2.r77c_min_five_density_range
#print axioms Main7A2.r77c_min_five_bounded_density
#print axioms Main7A2.r77c_main7_of_density_and_widecore
