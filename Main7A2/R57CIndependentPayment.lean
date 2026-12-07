import Main7A2.R56CIndependentHallClosed
import Main7.DeliveryBridgeD5

open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the independent no-six branch, every perfect matching leaves
four actual seven-neighbours per five-owner and at most four owners
per seven-support. Hall gives a genuine injective retained payment. -/
theorem r57c_independent_retained_payment (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    {J : G.Subgraph} (hJ : J.IsPerfectMatching)
    [DecidableRel (G.deleteEdges J.edgeSet).Adj] :
    ∃ f : ↥(degreeClass G 5) → ↥(degreeClass G 7),
      Function.Injective f ∧ ∀ v : ↥(degreeClass G 5),
      (G.deleteEdges J.edgeSet).Adj (f v : V) (v : V) := by
  classical
  let A := degreeClass G 5
  let Q := degreeClass G 7
  let H := G.deleteEdges J.edgeSet
  obtain ⟨_,hQ⟩ := r54c_independent_five_hall_capacities hc hmin h6 hind
  have row (v : V) (hv : v ∈ A) : (Q.bipartiteAbove H.Adj v).card = 4 := by
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hd := degree_deletePerfectMatching hJ v
    have he : Q.bipartiteAbove H.Adj v = H.neighborFinset v := by
      ext w
      rw [mem_bipartiteAbove,SimpleGraph.mem_neighborFinset]
      constructor
      · exact And.right
      · intro e
        have eg : G.Adj v w := (G.deleteEdges_le J.edgeSet) e
        have hn : G.degree w ≠ 5 := fun h => hind v w hv5 h eg
        have hw := hmin w
        have hu := hc.max_degree_le w
        have h6w := h6 w
        exact ⟨(mem_degreeClass G w 7).2 (by omega),e⟩
    rw [he,SimpleGraph.card_neighborFinset_eq_degree]
    change H.degree v + 1 = G.degree v at hd
    omega
  let L (v : ↥A) := Q.bipartiteAbove H.Adj (v : V)
  have hall (X : Finset ↥A) : X.card ≤ (X.biUnion L).card := by
    let N := X.biUnion L
    have hc' : X.card * 4 ≤ N.card * 4 := by
      apply card_mul_le_card_mul (fun (v : ↥A) w => H.Adj (v : V) w)
      · intro v hv
        have he : N.bipartiteAbove (fun (v : ↥A) w => H.Adj (v : V) w) v = L v := by
          ext w
          rw [mem_bipartiteAbove]
          constructor
          · intro h
            obtain ⟨u,_,hu⟩ := mem_biUnion.mp h.1
            exact (mem_bipartiteAbove H.Adj).mpr ⟨((mem_bipartiteAbove H.Adj).mp hu).1,h.2⟩
          · intro h
            exact ⟨mem_biUnion.mpr ⟨v,hv,h⟩,((mem_bipartiteAbove H.Adj).mp h).2⟩
        rw [he]
        exact (row v v.property).ge
      · intro w hw
        obtain ⟨v,_,hv⟩ := mem_biUnion.mp hw
        have hwQ : w ∈ Q := ((mem_bipartiteAbove H.Adj).mp hv).1
        apply le_trans _ (hQ w hwQ)
        refine card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
        intro v hv
        exact (mem_bipartiteBelow G.Adj).mpr ⟨v.property,(G.deleteEdges_le J.edgeSet) ((mem_bipartiteBelow (fun (v : ↥A) w => H.Adj (v : V) w)).mp hv).2⟩
    change X.card ≤ N.card
    omega
  obtain ⟨f,hfi,hfm⟩ := (all_card_le_biUnion_card_iff_existsInjective' L).mp hall
  let g : ↥A → ↥Q := fun v => ⟨f v,((mem_bipartiteAbove H.Adj).mp (hfm v)).1⟩
  refine ⟨g,fun v w h => hfi (congrArg Subtype.val h),?_⟩
  intro v
  exact ((mem_bipartiteAbove H.Adj).mp (hfm v)).2.symm

/-- The number of independent five-owners is at most eight, by
the original nonnegative charges and their quarter-unit lower bound. -/
theorem r57c_independent_five_count (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    (degreeClass G 5).card ≤ 8 := by
  classical
  let A := degreeClass G 5
  have hC := r67_C_empty_low_excess hc hS
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have hlow : ∀ v ∈ A, (1/4:ℚ) ≤ clmzCharge G v := by
    intro v hv
    have hv5 := (mem_degreeClass G v 5).1 hv
    exact r68_independent_five_ge_quarter hc hC hv5 (fun w e hw => hind v w hv5 hw e)
  have hl := sum_le_sum (s := A) hlow
  have hu := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (subset_univ A)
    (fun v _ _ => hnon v)
  rw [clmzCharge_total] at hu
  have he := r51c_excess_two G hc hS
  have hE := defectSum_eq G
  unfold edgeCount vertexCount at hE
  have hT : (2:ℚ) * G.edgeFinset.card - 6 * Fintype.card V = 2 := by
    exact_mod_cast (show 2*(G.edgeFinset.card:ℤ)-6*(Fintype.card V:ℤ)=2 by omega)
  rw [hT] at hu
  simp only [sum_const,nsmul_eq_mul] at hl
  have hcard : (A.card:ℚ) ≤ 8 := by linarith
  exact_mod_cast hcard

/-- The large even independent branch is now reduced exactly to
the explicitly stated small-full-set six-critical density theorem.
No matching, payment or K4,5 exclusion is assumed. -/
theorem r57c_independent_no_six_contradiction (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (h6 : ∀ v, G.degree v ≠ 6)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (density : ∀ (F : SimpleGraph V), ∀ [Fintype F.support],
      SmallSixCriticalDensity F.support 10) : False := by
  classical
  obtain ⟨J,hJ⟩ := r56c_independent_five_matching hc hS hmin h6 hind
  obtain ⟨f,hfi,hfe⟩ := r57c_independent_retained_payment hc hmin h6 hind hJ
  have hA := r57c_independent_five_count hc hS hind
  have hFive : FiveVertices G = degreeClass G 5 := by ext v; simp [FiveVertices,degreeClass]
  have hQ := (r51c_min_five_profile G hc hS hmin).1
  rw [hFive] at hQ
  exact no_sevenCritical_of_min_five_perfect_payment hc hJ hmin hS 10
    (by change (degreeClass G 7).card ≤ 10; omega) f hfi hfe density

end Main7A2
#print axioms Main7A2.r57c_independent_retained_payment
#print axioms Main7A2.r57c_independent_five_count
#print axioms Main7A2.r57c_independent_no_six_contradiction
