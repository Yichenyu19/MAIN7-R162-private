import Main7A2.R44CTight45PoolCharge
import Main7A2.R44CTightLongSharp
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A private support of the five root forces enough additional
clean vertices to pay for every common support of the tight pair. -/
theorem r44c_tight45_clean_capacity (hc : SevenCritical G)
    {x y : V} (hx : G.degree x = 4) (hy : G.degree y = 5)
    (e : G.Adj x y) :
    (Tight45Pool G x y).card + (ActualClean G).card ≥ 7 := by
  classical
  let U := Tight45Pool G x y
  have hX : (fullNeighbours G x).card = 3 := by
    rw [tight_fullNeighbours_eq_erase G hc e (by omega) (by omega),
      card_erase_of_mem ((G.mem_neighborFinset x y).2 e),
      SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hY : (fullNeighbours G y).card = 4 := by
    rw [tight_fullNeighbours_eq_erase G hc e.symm (by omega) (by omega),
      card_erase_of_mem ((G.mem_neighborFinset y x).2 e.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  obtain ⟨q,hq,hqx⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G x).card < (fullNeighbours G y).card by omega)
  obtain ⟨eyq,hq7⟩ := (mem_fullNeighbours G y q).1 hq
  have hqU : q ∈ U := mem_union_right _ hq
  have hxq : x ≠ q := by intro h; rw [← h,hx] at hq7; omega
  have enqx : ¬ G.Adj q x := fun h => hqx ((mem_fullNeighbours G x q).2 ⟨h.symm,hq7⟩)
  let N := (G.neighborFinset q).erase y
  let W := N \ U
  have hN : N.card = 6 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset q y).2 eyq.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hq7]
  have hcover : N ⊆ U.erase q ∪ W := by
    intro w hw
    by_cases hu : w ∈ U
    · have hqw := (G.mem_neighborFinset q w).1 (mem_erase.mp hw).2
      exact mem_union_left _ (mem_erase.mpr ⟨hqw.ne.symm,hu⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hw,hu⟩)
  have hcard := card_le_card hcover
  have hcu := card_union_le (U.erase q) W
  have he := card_erase_add_one hqU
  have hsum : 7 ≤ U.card + W.card := by omega
  have hW : W ⊆ ActualClean G := by
    intro w hw
    obtain ⟨hwN,hwu⟩ := mem_sdiff.mp hw
    obtain ⟨hwy,hwq⟩ := mem_erase.mp hwN
    have eqw := (G.mem_neighborFinset q w).1 hwq
    have hxw : x ≠ w := by intro h; subst w; exact enqx eqw
    obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
    have hw7 := tight_path_full_of_second_nonfull hc.no_seven_colour e (by omega) (by omega)
      hxq hxw hwy.symm eyq eqw.symm φ
    have hwL : lowHits G w = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨ewt,ht5⟩ := (mem_lowHits G w t).1 ht
      have hxt : x ≠ t := by
        intro h
        subst t
        exact hwu (mem_union_left _ ((mem_fullNeighbours G x w).2 ⟨ewt.symm,hw7⟩))
      have hyt : y ≠ t := by
        intro h
        subst t
        exact hwu (mem_union_right _ ((mem_fullNeighbours G y w).2 ⟨ewt.symm,hw7⟩))
      have hqt : q ≠ t := by intro h; rw [← h,hq7] at ht5; omega
      have h := r44c_tight_long_degree_six hc e (.inl hx) (by omega)
        eyq eqw ewt hxq hxw hxt hwy.symm hyt hqt
      omega
    exact mem_filter.mpr ⟨mem_univ _,hw7,by simp [hwL]⟩
  have hle := card_le_card hW
  change U.card + (ActualClean G).card ≥ 7
  omega

/-- Low excess rules out all tight four-five edges, with no
remaining palette, charge or receiver premise. -/
theorem r44c_no_tight45 (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 4) (hy : G.degree y = 5) :
    ¬ G.Adj x y := by
  classical
  intro e
  have h1 := r44c_tight45_pool_charge G hc hS hx hy e
  have h2 := r44c_tight45_clean_capacity G hc hx hy e
  have h2q : (7:ℚ) ≤ ((Tight45Pool G x y).card:ℚ) + (ActualClean G).card := by exact_mod_cast h2
  have h3 := r43c_ordinary_joint_budget G hc hS
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 := single_le_sum (f := clmzCharge G) (fun v _ => hnon v)
    ((mem_degreeClass G x 4).2 hx)
  have h5 := single_le_sum (f := clmzCharge G) (fun v _ => hnon v)
    (show y ∈ FiveVertices G from mem_filter.mpr ⟨mem_univ _,hy⟩)
  linarith

end Main7A2
#print axioms Main7A2.r44c_tight45_clean_capacity
#print axioms Main7A2.r44c_no_tight45
