import Main7A2.Lean0R143ThreeLowOriginalBounds
import Main7A2.Lean0R143FourLowOriginalBounds
import Main7A2.Lean2R143FullHighTerminal

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.Lean0R143
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Derive the two R95/R46 row-cap contracts for both k=2 and k=3
from the original graph, then invoke the already verified common
five-population full-high terminal. This retires the artificial
row-cap premises from that terminal on the classified full-high domain. -/
theorem full_high_population_impossible_of_original_rows
    (density : Main7A2.Lean2R143.KernelLight.BoundedDensity.{u})
    (hc : SevenCritical G) (hS : defectSum G=2)
    (hmin : ∀ v, 4≤G.degree v)
    (x : V) (hx : G.degree x=5) (hfive : ∀ v, G.degree v=5 → v=x)
    (k : ℕ)
    (hA : (univ.filter (fun v : V => G.degree v=4)).card=k)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hcases : (k=2 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=0 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=1)) ∨
      (k=3 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=1 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=2 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=5)))
    (hfull : ∀ a, G.degree a≤5 → ∀ q, G.Adj a q → G.degree q=7) :
    False := by
  classical
  let A : Finset V := univ.filter (fun v : V => G.degree v=4)
  let L : Finset V := insert x A
  let xx : ↥L := ⟨x,mem_insert_self _ _⟩
  have hxA : x∉A := by
    intro h
    have h4 := (mem_filter.mp h).2
    omega
  have hL : L.card=k+1 := by
    change (insert x A).card=k+1
    rw [card_insert_of_notMem hxA]
    simpa [A] using hA
  have hfour (a : ↥L) (ha : a≠xx) : G.degree (a:V)=4 := by
    have ham : (a:V)∈insert x A := a.property
    rcases mem_insert.mp ham with h|h
    · exact False.elim (ha (Subtype.ext h))
    · exact (mem_filter.mp h).2
  have hfullL : ∀ a : ↥L, ∀ q, G.Adj (a:V) q → G.degree q=7 := by
    intro a q e
    have hdeg : G.degree (a:V)≤5 := by
      by_cases ha : a=xx
      · have he : (a:V)=x := congrArg Subtype.val ha
        rw [he,hx]
        -- The degree equality closes the bound directly.
      · rw [hfour a ha]
        omega
    exact hfull (a:V) hdeg q e
  have hk : k=2 ∨ k=3 := hcases.elim
    (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2 := by
    intro q hq
    rcases hk with hk2|hk3
    · have hL3 : L.card=3 := by omega
      have hA2 : (univ.filter (fun v : V => G.degree v=4)).card≤2 := by omega
      have hrow := three_low_full_high_original_bounds hc (by omega)
        L xx hL3 hx hfour hmin hfive hA2 hfullL
      exact hrow.2.2.1 q hq
    · have hL4 : L.card=4 := by omega
      have hA3 : (univ.filter (fun v : V => G.degree v=4)).card≤3 := by omega
      have hrow := Main7A2.Lean0R143.four_low_full_high_original_bounds
        hc (by omega) L xx hL4 hx hfour hmin hfive hA3 hfullL
      exact hrow.2.2.1 q hq
  have hshare : ∀ a, G.degree a=4 →
      ((G.neighborFinset a).filter (fun q =>
        ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2 := by
    intro a ha
    rcases hk with hk2|hk3
    · have hL3 : L.card=3 := by omega
      have hA2 : (univ.filter (fun v : V => G.degree v=4)).card≤2 := by omega
      have hrow := three_low_full_high_original_bounds hc (by omega)
        L xx hL3 hx hfour hmin hfive hA2 hfullL
      exact hrow.2.2.2 a ha
    · have hL4 : L.card=4 := by omega
      have hA3 : (univ.filter (fun v : V => G.degree v=4)).card≤3 := by omega
      have hrow := Main7A2.Lean0R143.four_low_full_high_original_bounds
        hc (by omega) L xx hL4 hx hfour hmin hfive hA3 hfullL
      exact hrow.2.2.2 a ha
  exact Main7A2.Lean2R143.full_high_population_impossible
    density hc hS hmin x hx hfive k hA hQ hcases hfull hcap hshare

end Main7A2.Lean0R143
#print axioms Main7A2.Lean0R143.full_high_population_impossible_of_original_rows
