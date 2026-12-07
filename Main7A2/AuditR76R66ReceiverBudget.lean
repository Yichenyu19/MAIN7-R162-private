import Main7A2.AuditR76R66ThreeReceivers
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R66's receiver pool R_c. -/
def R66Receivers (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  ActualClean G ∪ ActualFiveReceivers G ∪ PrivateQuarticSupports G

theorem r76_private_cubic_owner {y : V} (hy : y ∈ privateCubicSupports G) :
    G.degree y = 7 ∧ ∃ x, G.degree x = 3 ∧ G.Adj x y := by
  classical
  obtain ⟨hy7,hypos⟩ := mem_filter.mp (mem_sdiff.mp hy).1
  rw [r35c_neighboursIn_card] at hypos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
  exact ⟨(mem_degreeClass G y 7).1 hy7,x,
    (mem_degreeClass G x 3).1 (mem_filter.mp hx).1,(mem_filter.mp hx).2.symm⟩

/-- The private-quartic receiver set is disjoint from the other two
actual receiver types. -/
theorem r76_quartic_receiver_disjoint :
    Disjoint (ActualClean G ∪ ActualFiveReceivers G) (PrivateQuarticSupports G) := by
  classical
  apply disjoint_left.mpr
  intro w hw hq
  obtain ⟨_,_,v,hv,hL⟩ := mem_filter.mp hq
  rcases mem_union.mp hw with h | h
  · obtain ⟨_,_,h0⟩ := mem_filter.mp h
    rw [hL,card_singleton] at h0
    omega
  · obtain ⟨_,_,u,hu,hL'⟩ := mem_filter.mp h
    have he : v = u := by
      have hm : v ∈ lowHits G w := by rw [hL]; simp
      rw [hL',mem_singleton] at hm
      exact hm
    rw [he] at hv
    omega

/-- D.7 first conclusion in the ordinary low-excess region,
combining the previous actual receiver theorem with the local
no-private-quartic two-receiver lemma. -/
theorem r76_private_cubic_two_receivers (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) {y : V} (hy : y ∈ privateCubicSupports G) :
    2 ≤ neighboursIn G (R66Receivers G) y := by
  classical
  obtain ⟨hy7,x,hx3,exy⟩ := r76_private_cubic_owner hy
  by_cases hq : ∃ w ∈ PrivateQuarticSupports G, G.Adj y w
  · obtain ⟨w,hw,eyw⟩ := hq
    have h1 := r35c_private_cubic_receiver G hc hy
    rw [r35c_neighboursIn_card] at h1 ⊢
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y)).card by omega)
    obtain ⟨hvR,eyv⟩ := mem_filter.mp hv
    have hvw : v ≠ w := by
      intro h
      exact disjoint_left.mp r76_quartic_receiver_disjoint (h ▸ hvR) hw
    have hsub : ({v,w}:Finset V) ⊆ (R66Receivers G).filter (G.Adj y) := by
      intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨mem_union_left _ hvR,eyv⟩
      · exact mem_filter.mpr ⟨mem_union_right _ hw,eyw⟩
    have h := card_le_card hsub
    rw [card_pair hvw] at h
    omega
  · have h := AuditReceiver.General.r40c_two_receivers_of_no_adjacent_private_four hc exy hx3 hy7
      (fun v hv => by have hm := r68_ordinary_min_degree hc hS v; omega)
      (fun w z e hw hz hL => hq ⟨w,mem_filter.mpr ⟨mem_univ _,hw,z,hz,hL⟩,e⟩)
    rw [r35c_neighboursIn_card] at h ⊢
    have hsub : (ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y) ⊆
        (R66Receivers G).filter (G.Adj y) := by
      intro w hw
      exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
    have he := card_le_card hsub
    omega

theorem r76_rigid_cubic_three_receivers (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card ≤ 1)
    {y : V} (hy : y ∈ RigidCubicSupports G) :
    3 ≤ neighboursIn G (R66Receivers G) y := by
  classical
  obtain ⟨hyL,s,hs,e⟩ := mem_filter.mp hy
  obtain ⟨hs6,t,ht,est⟩ := mem_filter.mp hs
  have hs' := (mem_degreeClass G s 6).1 hs6
  obtain ⟨hy7,x,hx,exy⟩ := r76_private_cubic_owner hyL
  have htx : t ≠ x := by
    intro h
    subst t
    have hs7 := r68_cubic_neighbours_full hc hS hx est.symm
    omega
  have hty : t ≠ y := by intro h; rw [h,hy7] at ht; omega
  exact r76_rigid_three_receivers hc exy hx hy7 hs' ht htx hty e est hz

/-- The unified ordinary receiver inequality appearing immediately
before equation (*) in R66 Appendix O. -/
theorem r76_rigid_receiver_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card ≤ 1) :
    6*((degreeClass G 3).card:ℤ) +
      edgesBetween G (privateCubicSupports G) (RigidSix G) ≤
      edgesBetween G (privateCubicSupports G) (R66Receivers G) := by
  classical
  let L := privateCubicSupports G
  let W := RigidSix G
  let R := R66Receivers G
  have hper (y : V) (hy : y ∈ L) :
      2 + neighboursIn G W y ≤ neighboursIn G R y := by
    have hb := r76_private_cubic_two_receivers hc hS hy
    have hcap : neighboursIn G W y ≤ 1 := by
      have hsub : W.filter (G.Adj y) ⊆ (degreeClass G 6).filter (G.Adj y) :=
        filter_subset_filter _ (filter_subset _ _)
      have h := card_le_card hsub
      have hh := r74_cubic_support_six_capacity hc hy
      rw [r35c_neighboursIn_card] at hh ⊢
      omega
    by_cases h : y ∈ RigidCubicSupports G
    · have h3 := r76_rigid_cubic_three_receivers hc hS hz h
      change 3 ≤ neighboursIn G R y at h3
      omega
    · have hempty : W.filter (G.Adj y) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hwW,e⟩ := mem_filter.mp hw
        exact h (mem_filter.mpr ⟨hy,w,hwW,e⟩)
      rw [r35c_neighboursIn_card,hempty,card_empty]
      simpa [R] using hb
  have hh := sum_le_sum (s := L) hper
  rw [sum_add_distrib] at hh
  simp only [sum_const,nsmul_eq_mul] at hh
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero] at hL
  change L.card = 3*(degreeClass G 3).card at hL
  change 6*((degreeClass G 3).card:ℤ) + (∑ y ∈ L, neighboursIn G W y) ≤
      ∑ y ∈ L, neighboursIn G R y
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r76_private_cubic_owner
#print axioms Main7A2.AuditSpecial.r76_private_cubic_two_receivers
#print axioms Main7A2.AuditSpecial.r76_rigid_cubic_three_receivers
#print axioms Main7A2.AuditSpecial.r76_rigid_receiver_budget
