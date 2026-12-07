import Main7.FanAdjacency

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Lean2R153
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No original quartic can meet another low vertex in the zero-six
singleton profile. The degree-sum inequality excludes quartic-quartic
edges, and the unique five-owner has only full neighbours. -/
theorem zero_six_all_low_full (hc : SevenCritical G)
    (x : V) (dx : G.degree x=5)
    (hfive : ∀ v, G.degree v=5 → v=x)
    (hmin : ∀ v, 4≤G.degree v)
    (hw : (univ.filter (fun v : V => G.degree v=6)).card=0)
    (hxfull : ∀ q, G.Adj x q → G.degree q=7) :
    ∀ v, G.degree v≤5 → ∀ q, G.Adj v q → G.degree q=7 := by
  classical
  intro v hv q e
  have hvmin := hmin v
  by_cases h5 : G.degree v=5
  · have hvx := hfive v h5
    subst v
    exact hxfull q e
  have hv4 : G.degree v=4 := by omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hsum := φ.adj_degree_sum_ge e hc.no_seven_colour
  have hq5 : G.degree q≠5 := by
    intro h
    have hqx := hfive q h
    subst q
    have hh := hxfull v e.symm
    omega
  have hq6 : G.degree q≠6 := by
    intro h
    have hmem : q∈univ.filter (fun z : V => G.degree z=6) :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    have hpos := card_pos.mpr ⟨q,hmem⟩
    omega
  have hqmax := hc.max_degree_le q
  omega

end Main7A2.Lean2R153
#print axioms Main7A2.Lean2R153.zero_six_all_low_full
