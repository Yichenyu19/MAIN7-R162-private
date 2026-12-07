import Main7A2.Lean0R143FullHighRowsAndTerminal
import Main7A2.Lean0R143BoundedDensityAdapter
import Main7A2.R51CExactOrdinaryProfile

open Finset Main7 Main7A2.AuditParity Main7A2.AuditSpecial
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean0R144
universe u

/-- Arithmetic entrance to the five R92 full-high populations.
The cross-incidence bounds are stated over integers, not truncated
natural subtraction. -/
theorem population_cases (k w : ℕ)
    (hk : k = 2 ∨ k = 3)
    (hpos : k = 3 → 0 < w)
    (hbudget : (w:ℤ)*2 ≤ (k:ℤ)+7)
    (hcross : (w:ℤ)*(7-(w:ℤ)) ≤ (k:ℤ)+7) :
    (k=2 ∧ (w=0 ∨ w=1)) ∨
    (k=3 ∧ (w=1 ∨ w=2 ∨ w=5)) := by
  have hw : w ≤ 5 := by omega
  rcases hk with rfl | rfl <;> interval_cases w <;> norm_num at *

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The R92 five-population terminal now takes the original graph,
the full-high single-owner geometry, and numerical bounds, with
neither a density assumption nor an exact full-population assumption. -/
theorem single_full_high_impossible
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 4 ≤ G.degree v)
    (x : V) (hx : G.degree x = 5)
    (hfive : ∀ v, G.degree v = 5 → v=x)
    (hxfull : ∀ q, G.Adj x q → G.degree q = 7)
    (hk : (degreeClass G 4).card = 2 ∨ (degreeClass G 4).card = 3)
    (hpos : (degreeClass G 4).card = 3 → 0 < (degreeClass G 6).card)
    (hbudget : ((degreeClass G 6).card:ℤ)*2 ≤ ((degreeClass G 4).card:ℤ)+7)
    (hcross : ((degreeClass G 6).card:ℤ)*(7-((degreeClass G 6).card:ℤ)) ≤
        ((degreeClass G 4).card:ℤ)+7) : False := by
  classical
  have h3 : degreeClass G 3 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hd := (mem_degreeClass G v 3).1 hv
    have hh := hmin v
    omega
  have h5 : FiveVertices G = {x} := by
    ext v
    constructor
    · intro hv
      exact mem_singleton.mpr (hfive v (mem_filter.mp hv).2)
    · intro hv
      have he : v = x := mem_singleton.mp hv
      subst v
      exact mem_filter.mpr ⟨mem_univ _,hx⟩
  have hQ := r51c_full_degree_count G hc hS
  rw [h3,h5,card_empty,card_singleton] at hQ
  have hfull (a : V) (ha : G.degree a ≤ 5) (q : V) (e : G.Adj a q) :
      G.degree q = 7 := by
    have hm := hmin a
    by_cases h : G.degree a = 4
    · exact r51c_quartic_all_full G hc hS h q e
    · have h' : G.degree a = 5 := by omega
      exact hxfull q (hfive a h' ▸ e)
  have hcases := population_cases (degreeClass G 4).card (degreeClass G 6).card
    hk hpos hbudget hcross
  exact Main7A2.Lean0R143.full_high_population_impossible_of_original_rows
    Main7A2.Lean0R143.bounded_density hc (r51c_excess_two G hc hS)
    hmin x hx hfive (degreeClass G 4).card rfl (by
      change (degreeClass G 7).card = 2*(degreeClass G 4).card+3
      omega) hcases hfull

end Main7A2.Lean0R144
#print axioms Main7A2.Lean0R144.population_cases
#print axioms Main7A2.Lean0R144.single_full_high_impossible
