import Main7A2.R76CMinFiveTerminal
open Main7 Finset
noncomputable section
namespace Main7A2.Collab
universe u

/-- Exact external LMZ Theorem 4.1 interface on arbitrary finite
simple six-critical graphs. This is a proposition, not an axiom. -/
def LMZDensity : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    SixCritical H → 3 ≤ 2 * edgeCount H - 5 * vertexCount (V := W)

theorem lmz_kernel_density {V : Type u} [Fintype V]
    (h : LMZDensity.{u}) : SixSupport.KernelDensity V := by
  intro F _ _ hF
  exact h F.support (F.induce F.support) hF

theorem lmz_small_density {W : Type u} [Fintype W]
    (h : LMZDensity.{u}) (q : ℕ) : SmallSixCriticalDensity W q := by
  intro H _ hH _
  exact h W H hH

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The entire minimum-five branch needs only one published
external density statement, not two independent hypotheses. -/
theorem min_five_from_lmz (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (h : LMZDensity.{u}) : False := by
  apply r76c_min_five_impossible hc hS hmin
  · intro F _
    exact lmz_small_density h 10
  · exact lmz_kernel_density h

/-- Paper edge bound on the minimum-five domain, conditional
precisely on the single explicitly named external theorem. -/
theorem min_five_edge_bound_from_lmz (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (h : LMZDensity.{u}) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply edge_bound_of_defect_ge_four G
  by_contra hn
  obtain ⟨t,ht⟩ := defectSum_even G
  exact min_five_from_lmz hc (by omega) hmin h

end Main7A2.Collab
#print axioms Main7A2.Collab.lmz_kernel_density
#print axioms Main7A2.Collab.lmz_small_density
#print axioms Main7A2.Collab.min_five_from_lmz
#print axioms Main7A2.Collab.min_five_edge_bound_from_lmz
