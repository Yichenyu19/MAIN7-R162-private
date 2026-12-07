import Main7A2.R50CCubicCommonSupports
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Positive cubic population is impossible in a four-element
full pool adjacent to a six-root of a four--six edge. -/
theorem r50c_four_pool_positive_cubic_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {s p : V} (R : FourSixRoot G s p)
    {U : Finset V} (hU : ∀ u ∈ U, G.degree u = 7 ∧ G.Adj s u)
    (hcard : U.card = 4)
    (hpart : degreeClass G 7 = U ∪ privateCubicSupports G)
    (hg : 0 < (degreeClass G 3).card) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  obtain ⟨c,hcR'⟩ := R.common_singleton hc φ
  have hcR : c ∈ commonPresent φ := by rw [hcR']; simp
  let L := privateCubicSupports G
  let E := CubicCommonSupports φ c
  let D := L \ E
  let X := ColourNeighbours φ s c
  have hX : X.card ≤ 1 := r50c_colour_neighbours_card φ s c
  have hE : E.card ≤ (degreeClass G 3).card := r50c_cubic_common_card φ c
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hL
  change L.card + 0 = 3*(degreeClass G 3).card at hL
  have hsub : E ⊆ L := filter_subset _ _
  have hD : D.card ≥ 2*(degreeClass G 3).card := by
    change (L \ E).card ≥ _
    rw [card_sdiff_of_subset hsub]
    omega
  have cover (w : V) (hw : w ∈ D) :
      U.filter (G.Adj w) ⊆ X ∪ ColourNeighbours φ w c := by
    obtain ⟨z,j,hw7,hz,hj⟩ := r50c_noncommon_cubic_leg hc hS R φ c hw
    exact r50c_noncommon_pool_cover hc R hw7 hz hU φ hcR j hj
  have lower (w : V) (hw : w ∈ D) :
      2 ≤ (U.filter (G.Adj w)).card :=
    (r50c_pool_cubic_lower G hc hS hpart (mem_sdiff.mp hw).1).1
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  have hg1 : (degreeClass G 3).card ≠ 1 := by
    intro h
    have h3 := (r50c_pool_cubic_lower G hc hS hpart (mem_sdiff.mp hw).1).2 h
    have hle := card_le_card (cover w hw)
    have hsum := card_union_le X (ColourNeighbours φ w c)
    have h1 := r50c_colour_neighbours_card φ w c
    omega
  have hUX : (U ∩ X).Nonempty := by
    by_contra hn
    have hcov : U.filter (G.Adj w) ⊆ ColourNeighbours φ w c := by
      intro u hu
      rcases mem_union.mp (cover w hw hu) with huX | huC
      · exact False.elim (hn ⟨u,mem_inter.mpr ⟨(mem_filter.mp hu).1,huX⟩⟩)
      · exact huC
    have h := card_le_card hcov
    have h1 := r50c_colour_neighbours_card φ w c
    have h2 := lower w hw
    omega
  have hUX1 := card_pos.mpr hUX
  have hcap : (U \ X).card ≤ 3 := by
    have h := card_sdiff_add_card_inter U X
    rw [hcard] at h
    omega
  have find (v : V) (hv : v ∈ D) : ∃ u ∈ U \ X, u ∈ ColourNeighbours φ v c := by
    have h : ¬ U.filter (G.Adj v) ⊆ X := by
      intro hh
      have he := card_le_card hh
      have h2 := lower v hv
      omega
    obtain ⟨u,hu,hun⟩ := not_subset.mp h
    have hC := (mem_union.mp (cover v hv hu)).resolve_left hun
    exact ⟨u,mem_sdiff.mpr ⟨(mem_filter.mp hu).1,hun⟩,hC⟩
  let pick (v : V) : V := if hv : v ∈ D then (find v hv).choose else v
  have hp (v : V) (hv : v ∈ D) :
      pick v ∈ U \ X ∧ pick v ∈ ColourNeighbours φ v c := by
    simpa only [pick,dif_pos hv] using (find v hv).choose_spec
  have inj : Set.InjOn pick D := by
    intro v hv v' hv' he
    have hvc := (hp v hv).2
    have hvc' := (hp v' hv').2
    simp only [ColourNeighbours,mem_filter,mem_univ,true_and] at hvc hvc'
    obtain ⟨e,h⟩ := hvc
    obtain ⟨e',h'⟩ := hvc'
    have hvC : v ∈ ColourNeighbours φ (pick v) c := by
      simp only [ColourNeighbours,mem_filter,mem_univ,true_and]
      exact ⟨e.symm,(φ.symmetric e.symm).trans h⟩
    have hv'C : v' ∈ ColourNeighbours φ (pick v) c := by
      rw [he]
      simp only [ColourNeighbours,mem_filter,mem_univ,true_and]
      exact ⟨e'.symm,(φ.symmetric e'.symm).trans h'⟩
    exact (card_le_one.mp (r50c_colour_neighbours_card φ (pick v) c)) v hvC v' hv'C
  have hmap : D.image pick ⊆ U \ X := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact (hp v hv).1
  have hlast := card_le_card hmap
  rw [card_image_of_injOn inj] at hlast
  omega

end Main7A2
#print axioms Main7A2.r50c_four_pool_positive_cubic_impossible
