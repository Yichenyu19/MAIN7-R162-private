import Main7A2.AuditR84R66SharedSixGeometry
open Main7 Finset Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A shore with no outgoing payment retains at least its initial
charge. This uses the actual CLMZ directed transfers. -/
theorem closed_shore_charge (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (U : Finset V) (hout : ∀ v ∈ U, ∀ w ∉ U, clmzSend G v w = 0) :
    (∑ v ∈ U, ((G.degree v:ℚ)-6)) ≤ 2 := by
  classical
  have hsum (v : V) (hv : v ∈ U) : ∑ w, clmzSend G v w = ∑ w ∈ U, clmzSend G v w :=
    (sum_subset (subset_univ U) (fun w _ hw => hout v hv w hw)).symm
  have hin (v : V) : (∑ w ∈ U, clmzSend G w v) ≤ ∑ w, clmzSend G w v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => clmzSend_nonneg G w v)
  have hpay : (∑ v ∈ U, ((G.degree v:ℚ)-6)) ≤ ∑ v ∈ U, clmzCharge G v := by
    unfold clmzCharge
    rw [sum_add_distrib]
    have he : (∑ v ∈ U, ∑ w, clmzSend G v w) = ∑ v ∈ U, ∑ w ∈ U, clmzSend G w v := by
      calc
        _ = ∑ v ∈ U, ∑ w ∈ U, clmzSend G v w := sum_congr rfl hsum
        _ = _ := sum_comm
    have hi := sum_le_sum (fun v (_ : v ∈ U) => hin v)
    rw [sum_sub_distrib (f := fun v => (G.degree v:ℚ)-6) (g := fun v => ∑ w, clmzSend G v w),he]
    linarith
  have hall : (∑ v ∈ U, clmzCharge G v) ≤ ∑ v, clmzCharge G v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => r68_ordinary_nonneg hc hS v)
  exact hpay.trans (hall.trans (pure_charge_total_le_two hS))

namespace SharedSixBoundary
variable {s x y : V} (R : SharedSixBoundary G s x y)

theorem outer_spec {v : V} : v ∈ R.outer ↔ v ∉ R.core ∧ ∃ t ∈ R.core, G.Adj t v := by
  simp [outer]

theorem outer_full (hc : SevenCritical G) {v : V} (hv : v ∈ R.outer) : G.degree v = 7 := by
  obtain ⟨hn,t,ht,e⟩ := R.outer_spec.mp hv
  exact R.one_edge_full hc ht hn e

theorem outer_card_ge_four : 4 ≤ R.outer.card := by
  classical
  have hsub : G.neighborFinset s ⊆ R.core.erase s ∪ R.outer := by
    intro v hv
    have e := (G.mem_neighborFinset s v).1 hv
    by_cases h : v ∈ R.core
    · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,h⟩)
    · exact mem_union_right _ (R.outer_spec.mpr ⟨h,s,by simp [core],e⟩)
  have h := card_le_card hsub
  have h' := card_union_le (R.core.erase s) R.outer
  rw [SimpleGraph.card_neighborFinset_eq_degree,R.hs] at h
  rw [card_erase_of_mem (show s ∈ R.core by simp [core]),R.core_card] at h'
  omega

theorem core_outer_disjoint : Disjoint R.core R.outer := by
  exact disjoint_left.mpr (fun _ hv hw => (R.outer_spec.mp hw).1 hv)

theorem core_initial : (∑ v ∈ R.core, ((G.degree v:ℚ)-6)) = -2 := by
  classical
  unfold core
  rw [sum_insert (by simp [R.ex.ne,R.hys.symm]),sum_pair R.hyx.symm]
  norm_num [R.hs,R.hx,R.hy]

theorem union_initial (hc : SevenCritical G) :
    (∑ v ∈ R.core ∪ R.outer, ((G.degree v:ℚ)-6)) = (R.outer.card:ℚ)-2 := by
  rw [sum_union R.core_outer_disjoint,R.core_initial]
  have he : (∑ v ∈ R.outer, ((G.degree v:ℚ)-6)) = (R.outer.card:ℚ) := by
    rw [sum_congr rfl (fun v hv => by rw [R.outer_full hc hv]; norm_num : ∀ v ∈ R.outer, ((G.degree v:ℚ)-6) = 1)]
    simp
  rw [he]
  ring

theorem union_closed (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    ∀ v ∈ R.core ∪ R.outer, ∀ w ∉ R.core ∪ R.outer, clmzSend G v w = 0 := by
  classical
  intro v hv w hw
  by_cases e : G.Adj v w
  · have hwD : w ∉ R.core := fun h => hw (mem_union_left _ h)
    rcases mem_union.mp hv with hv | hv
    · exact False.elim (hw (mem_union_right _ (R.outer_spec.mpr ⟨hwD,v,hv,e⟩)))
    · obtain ⟨hvD,t,ht,et⟩ := R.outer_spec.mp hv
      have hv7 := R.outer_full hc hv
      have hw7 := R.two_edge_full hc ht hvD hwD et e
      simp [clmzSend,e,hv7,hw7,no_parents_low_excess hc hS,no_B_at_low_excess hc hS,r67_C_empty_low_excess hc hS]
  · simp [clmzSend,e]

/-- On the tight four-vertex outer boundary an additional clean
full vertex exists strictly outside the entire boundary shore. -/
theorem extra_clean (hc : SevenCritical G) (hB : R.outer.card = 4) :
    ∃ w, w ∉ R.core ∪ R.outer ∧ w ∈ ActualClean G := by
  classical
  have hp : ∃ v ∈ G.neighborFinset x, v ∉ R.core := by
    have hlt : R.core.card < (G.neighborFinset x).card := by
      rw [R.core_card,SimpleGraph.card_neighborFinset_eq_degree,R.hx]
      decide
    exact exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨v,hv,hvD⟩ := hp
  have exv := (G.mem_neighborFinset x v).1 hv
  have hvB := R.outer_spec.mpr ⟨hvD,x,by simp [core],exv⟩
  let U := R.core ∪ R.outer
  have hvU : v ∈ U := mem_union_right _ hvB
  have hU : U.card = 7 := by
    dsimp [U]
    rw [card_union_of_disjoint R.core_outer_disjoint,R.core_card,hB]
  have hlt : (U.erase v).card < (G.neighborFinset v).card := by
    rw [card_erase_of_mem hvU,hU,SimpleGraph.card_neighborFinset_eq_degree,R.outer_full hc hvB]
    decide
  obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card hlt
  have evw := (G.mem_neighborFinset v w).1 hw
  have hwU : w ∉ U := fun h => hwn (mem_erase.mpr ⟨evw.ne.symm,h⟩)
  have hwD : w ∉ R.core := fun h => hwU (mem_union_left _ h)
  have hw7 := R.two_edge_full hc (show x ∈ R.core by simp [core]) hvD hwD exv evw
  have hl : (lowHits G w).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    have hzD : z ∉ R.core := fun h => hwU (mem_union_right _ (R.outer_spec.mpr ⟨hwD,z,h,ewz.symm⟩))
    have hz6 := R.three_edge_ge_six hc hvD hwD hzD exv evw ewz
    omega
  exact ⟨w,hwU,mem_filter.mpr ⟨mem_univ _,hw7,hl⟩⟩

include R in
/-- The full three-owner palette-boundary exclusion of R66
at excess at most two, without any second six-neighbour premise. -/
theorem impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2) : False := by
  classical
  let U := R.core ∪ R.outer
  have hinit := R.union_initial hc
  have hbound := closed_shore_charge hc hS U (R.union_closed hc hS)
  change (∑ v ∈ U, ((G.degree v:ℚ)-6)) = (R.outer.card:ℚ)-2 at hinit
  have hB := R.outer_card_ge_four
  have hBq : (4:ℚ) ≤ R.outer.card := by exact_mod_cast hB
  have hB' : R.outer.card = 4 := by
    have h : (R.outer.card:ℚ) = 4 := by linarith
    exact_mod_cast h
  obtain ⟨w,hw,hclean⟩ := R.extra_clean hc hB'
  obtain ⟨_,hw7,hL⟩ := mem_filter.mp hclean
  have hsend (z : V) : clmzSend G w z = 0 := by
    by_cases e : G.Adj w z
    · simp [clmzSend,e,hw7,hL,no_parents_low_excess hc hS,no_B_at_low_excess hc hS,r67_C_empty_low_excess hc hS]
    · simp [clmzSend,e]
  have hout : ∀ v ∈ insert w U, ∀ z ∉ insert w U, clmzSend G v z = 0 := by
    intro v hv z hz
    rcases mem_insert.mp hv with rfl | hv
    · exact hsend z
    · exact R.union_closed hc hS v hv z (fun h => hz (mem_insert_of_mem h))
  have h := closed_shore_charge hc hS (insert w U) hout
  rw [sum_insert hw,hw7,hinit,hB'] at h
  norm_num at h

end SharedSixBoundary

theorem r84_shared_six_common_table (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s x y : V} (e : G.Adj s x) (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hyx : y ≠ x) (f : (FanRoot G s x).Adj s y) :
    ∃ φ : ProperEdgeColouring (FanRoot G s x) 7, φ.colour f ∈ commonPresent φ := by
  classical
  by_contra hn
  have hcover := r78_shared_fan_cover hc e hs hx hy hyx f (fun φ h => hn ⟨φ,h⟩)
  exact (show SharedSixBoundary G s x y from ⟨e,hs,hx,hy,f.ne.symm,hyx,hcover⟩).impossible hc hS

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.closed_shore_charge
#print axioms Main7A2.AuditSpecial.SharedSixBoundary.extra_clean
#print axioms Main7A2.AuditSpecial.SharedSixBoundary.impossible
#print axioms Main7A2.AuditSpecial.r84_shared_six_common_table
