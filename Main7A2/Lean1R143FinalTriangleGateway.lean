import Main7A2.Lean1R143HighCountGateway
import Main7A2.Lean2R158PairIsolate
import Main7A2.Lean2R159TwoOwnerTerminal
import Main7A2.Lean0R160SingletonBridge
import Main7A2.Lean0R140DensityAudit
import Main7A2.R78CMainGateway

open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The remaining actual local triangle obstruction, not an axiom. -/
def SharedQuarticTriangleBound (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
    ∀ a b t : V, a ≠ b → G.degree a = 4 → G.degree b = 4 →
      t ∈ fullNeighbours G a ∩ fullNeighbours G b →
      (lowHits G t).card = 2 →
      (fullNeighbours G t ∩ fullNeighbours G a).card ≤ 1 ∧
      (fullNeighbours G t ∩ fullNeighbours G b).card ≤ 1

/-- The previous mixed classification reduces to one exact local
bound. All other branches have been retired by the graph endpoints. -/
theorem mixed_of_shared_quartic_triangle_bound (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hA : (FiveVertices G).Nonempty)
    (hmixed : (degreeClass G 3).Nonempty ∨ (degreeClass G 4).Nonempty)
    (htriangle : SharedQuarticTriangleBound G) : False := by
  classical
  by_cases hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y
  · have hp := card_pos.mpr hA
    by_cases ha1 : (FiveVertices G).card = 1
    · obtain ⟨x,hx⟩ := card_eq_one.mp ha1
      have hxA : x ∈ FiveVertices G := by rw [hx]; simp
      have dx := (mem_filter.mp hxA).2
      have hfive (v : V) (dv : G.degree v = 5) : v = x := by
        have hv : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
        rwa [hx,mem_singleton] at hv
      obtain ⟨a,b,t,hab,da,db,ht,hl,hh⟩ :=
        Main7A2.Lean0R160.singleton_triangle_obstruction hc hS x dx hfive
      obtain ⟨ha,hb⟩ := htriangle a b t hab da db ht hl
      omega
    · by_cases ha2 : (FiveVertices G).card = 2
      · exact Main7A2.Lean2R159.two_independent_impossible hc hS ha2 hind
      · exact independent_high_count_mixed_impossible hc hS (by omega) hind hmixed
  · push Not at hind
    obtain ⟨x,hx,y,hy,e⟩ := hind
    exact Main7A2.Lean2R158.adjacent_five_impossible hc hS e (mem_filter.mp hx).2 (mem_filter.mp hy).2

/-- Conditional final statement with the one precisely identified
remaining local premise. No density premise remains. -/
theorem main7_of_shared_quartic_triangle_bound (hc : SevenCritical G)
    (htriangle : SharedQuarticTriangleBound G) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply r78c_main7_of_bounded_density_and_mixed hc Lean0R140.density_verified
  intro hs hf hm
  exact mixed_of_shared_quartic_triangle_bound hc (by omega) hf hm htriangle

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.mixed_of_shared_quartic_triangle_bound
#print axioms Main7A2.Lean1R143.main7_of_shared_quartic_triangle_bound
