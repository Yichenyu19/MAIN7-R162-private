import Main7A2.Lean2R143FullHighHost
import Main7A2.Lean2R143BoundedKernelLight
import Main7A2.Lean2CubicPrivacyAdaptersLight
import Main7A2.CrossGroupMixedRetainedTerminal

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean2R143
open Main7A2.CrossGroupMixed
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sixCritical_of_positive_host (H : SimpleGraph V) [DecidableRel H.Adj]
    (hF : EdgeMinimalObstruction H 6)
    (hcap : ∀ v, H.degree v≤6) (hmin : ∀ v, 0<H.degree v) : SixCritical H := by
  classical
  obtain ⟨v,hv,w,e⟩ := hF.has_nonisolated_full_vertex hcap
  haveI : Nonempty V := ⟨v⟩
  refine ⟨?_,hcap,⟨v,hv⟩,hF.uncolourable,fun e => hF.colour_delete_edge e⟩
  refine ⟨?_⟩
  intro a b
  have ha : 0<(H.neighborFinset a).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin a
  have hb : 0<(H.neighborFinset b).card := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hmin b
  obtain ⟨a',ea⟩ := card_pos.mp ha
  obtain ⟨b',eb⟩ := card_pos.mp hb
  exact hF.reachable_of_edges ((H.mem_neighborFinset _ _).1 ea) ((H.mem_neighborFinset _ _).1 eb)

/-- The complete five-population full-high terminal. The remaining original
row bounds and population classification are explicit hypotheses. -/
theorem full_high_population_impossible (density : KernelLight.BoundedDensity.{u}) (hc : SevenCritical G)
    (hS : defectSum G=2) (hmin : ∀ v, 4≤G.degree v)
    (x : V) (hx : G.degree x=5) (hfive : ∀ v, G.degree v=5 → v=x)
    (k : ℕ)
    (hA : (univ.filter (fun v : V => G.degree v=4)).card=k)
    (hQ : (univ.filter (fun v : V => G.degree v=7)).card=2*k+3)
    (hcases : (k=2 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=0 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=1)) ∨
      (k=3 ∧ ((univ.filter (fun v : V => G.degree v=6)).card=1 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=2 ∨
      (univ.filter (fun v : V => G.degree v=6)).card=5)))
    (hfull : ∀ a, G.degree a≤5 → ∀ q, G.Adj a q → G.degree q=7)
    (hcap : ∀ q, G.degree q=7 →
      ((univ.filter (fun v : V => G.degree v≤5)).filter (G.Adj q)).card≤2)
    (hshare : ∀ a, G.degree a=4 → ((G.neighborFinset a).filter
      (fun q => ∃ b : V, G.degree b=4 ∧ b≠a ∧ G.Adj b q)).card≤2) : False := by
  classical
  obtain ⟨M,E,hm,hEdeg,hEc,hMV,hn,hR,hHcap,hex,hC,hodd,hx4,hA3⟩ :=
    full_high_host_data hc hS hmin x hx hfive k hA hQ hcases hfull hcap hshare
  let H := G.deleteEdges M.edgeSet
  letI : DecidableRel H.Adj := Classical.decRel _
  have hCapacity : KernelLight.Capacity H := hC
  have heq : inducedExcess H 5 univ = 2+(E.card:ℤ) := by
    rw [inducedExcess_univ_eq_twice_edges_sub]
    exact hex
  have hncol : ¬ HasKColouring H 6 := by
    rintro ⟨φ⟩
    exact hc.no_seven_colour ⟨φ.restoreMatching hm⟩
  by_cases he : E.card=0
  · exact hncol (KernelLight.bounded_host_colourable H density hn hR hHcap hCapacity (by omega))
  · obtain ⟨hconn,hstrict⟩ := hodd he
    rcases KernelLight.bounded_host_colourable_or_critical H density hn hR hHcap hCapacity
      hconn hstrict (by omega) with hcol|hcrit
    · exact hncol hcol
    · have hpos (v : V) : 0<H.degree v := by
        have h := (retained_classes_light hc hm E hEdeg hMV hmin v).1
        change 0<(G.deleteEdges M.edgeSet).degree v
        omega
      have hsix := sixCritical_of_positive_host H hcrit hHcap hpos
      apply retained_full_high_terminal (G:=G) (H:=H) (G.deleteEdges_le _) 
        (univ.filter (fun v : V => G.degree v=4)) x hx4
      · intro v hv
        exact hA3 v (mem_filter.mp hv).2
      · omega
      · intro v hv q ev
        rcases hv with hv|rfl
        · exact hfull v (by have := (mem_filter.mp hv).2; omega) q ev
        · exact hfull v (by omega) q ev
      · intro v hv
        obtain ⟨p,q,hne,ep,eq,_,_,hp,hq⟩ :=
          Main7A2.Lean2Equality.Physical.six_cubic_private_pair hsix (hA3 v (mem_filter.mp hv).2)
        exact ⟨p,q,hne,ep,eq,hp,hq⟩

end Main7A2.Lean2R143
#print axioms Main7A2.Lean2R143.sixCritical_of_positive_host
#print axioms Main7A2.Lean2R143.full_high_population_impossible
