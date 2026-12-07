import Main7A2.CollabDensityInterface
import Main7.SixDensityR5
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} [DecidableRel F.Adj]
universe u
set_option maxHeartbeats 3000000

/-- The cited six-critical interface entails actual edge minimality,
without a new colouring premise. -/
theorem sixCritical_edgeMinimal (hc : SixCritical F) :
    EdgeMinimalObstruction F 6 := by
  refine ⟨hc.no_six_colour,?_⟩
  intro J hJ
  by_contra hn
  have hb := not_le_of_gt hJ
  change ¬ (∀ ⦃v w : V⦄, F.Adj v w → J.Adj v w) at hb
  push Not at hb
  obtain ⟨v,w,ev,hnJ⟩ := hb
  exact hnJ (retains_root_of_uncolourable hJ.le hn (hc.edge_deletion_six_colour ev))

/-- The whole LMZ density conclusion is elementary when the actual
six-critical graph has minimum degree at least five. -/
theorem six_density_min_five (hc : SixCritical F)
    (hmin : ∀ v, 5 ≤ F.degree v) :
    3 ≤ 2 * edgeCount F - 5 * vertexCount (V := V) := by
  let Q := univ.filter (fun v : V => F.degree v=6)
  have hQ : 3 ≤ Q.card :=
    (sixCritical_edgeMinimal hc).three_full_candidates hc.degree_le_six Q
      (fun v hv => mem_filter.mpr ⟨mem_univ _,hv⟩)
  have he : inducedExcess F 5 univ = (Q.card:ℤ) := by
    unfold inducedExcess
    simp only [neighboursIn_univ]
    have hr (v : V) : (F.degree v:ℤ)-5 =
        if F.degree v=6 then 1 else 0 := by
      have hl := hmin v
      have hu := hc.degree_le_six v
      split <;> omega
    simp_rw [hr]
    rw [← sum_filter]
    simp [Q]
  rw [← inducedExcess_univ_eq_twice_edges_sub,he]
  exact_mod_cast hQ

/-- Only the lower-degree six-critical carriers remain in the
external LMZ interface. -/
theorem lmz_from_low_degree
    (low : ∀ (W : Type u) [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], SixCritical H →
      (∃ v, H.degree v < 5) →
      3 ≤ 2 * edgeCount H - 5 * vertexCount (V := W)) : LMZDensity.{u} := by
  intro W _ H _ hc
  classical
  by_cases h : ∀ v, 5 ≤ H.degree v
  · exact six_density_min_five hc h
  · push Not at h
    exact low W H hc h

end Main7A2.Collab
#print axioms Main7A2.Collab.sixCritical_edgeMinimal
#print axioms Main7A2.Collab.six_density_min_five
#print axioms Main7A2.Collab.lmz_from_low_degree
