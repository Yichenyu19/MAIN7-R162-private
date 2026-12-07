import Main7A2.AuditR81R66NearTightIsolation
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r81_two_receiver_pool (h4 : ∀ v, G.degree v ≠ 4)
    (hz : (ActualClean G).card = 0) :
    R66Receivers G = ActualFiveReceivers G := by
  classical
  have hQ : PrivateQuarticSupports G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,v,hv,_⟩ := mem_filter.mp hw
    exact h4 v hv
  simp [R66Receivers,card_eq_zero.mp hz,hQ]

theorem r81_two_receivers_saturation (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (h4 : ∀ v, G.degree v ≠ 4)
    (hz : (ActualClean G).card = 0) (hp : (ActualFiveReceivers G).card = 2) :
    (degreeClass G 3).card ≤ 2 ∧
      ((degreeClass G 3).card = 2 → ∀ v ∈ ActualFiveReceivers G,
        neighboursIn G (privateCubicSupports G) v = 6) := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  have hL7 (v : V) (hv : v ∈ L) : G.degree v = 7 := (r76_private_cubic_owner hv).1
  have hper (v : V) (hv : v ∈ L) : 2 ≤ neighboursIn G P v := by
    have h := r76_private_cubic_two_receivers hc hS hv
    rw [r81_two_receiver_pool h4 hz] at h
    exact h
  have hlo : 2*(L.card:ℤ) ≤ edgesBetween G L P := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) hper
    simpa [mul_comm] using h
  have hhi : edgesBetween G P L ≤ 6*(P.card:ℤ) := by
    unfold edgesBetween
    have h := sum_le_sum (s := P) (fun v hv => private_five_full_slots hL7 hv)
    simpa [mul_comm] using h
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero] at hL
  change L.card = 3*(degreeClass G 3).card at hL
  have he := edgesBetween_comm G L P
  change P.card = 2 at hp
  refine ⟨by omega,?_⟩
  intro hg v hv
  have h := single_le_sum (s := P) (f := fun w => 6-neighboursIn G L w)
    (fun w hw => sub_nonneg.mpr (private_five_full_slots hL7 hw)) hv
  rw [sum_sub_distrib] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have hh := private_five_full_slots hL7 hv
  change _ ≤ (P.card:ℤ)*6 - edgesBetween G P L at h
  change neighboursIn G L v = 6
  omega

theorem r81_no_mark_to_L (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2)
    {v s : V} (hv : v ∈ privateCubicSupports G) (hs : s ∈ MarkedSix G) :
    ¬ G.Adj v s := by
  intro e
  have hr : v ∈ RigidCubicSupports G :=
    mem_filter.mpr ⟨hv,s,r77_marked_subset_rigid hs,e⟩
  have h := r76_rigid_cubic_three_receivers hc hS (by omega : (ActualClean G).card ≤ 1) hr
  rw [r81_two_receiver_pool h4 hz] at h
  have hu := r77_nin_le_card (G := G) (ActualFiveReceivers G) v
  omega

theorem r81_saturated_receiver_no_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2) (hg : (degreeClass G 3).card = 2)
    {v s : V} (hv : v ∈ ActualFiveReceivers G) (hs : G.degree s = 6) :
    ¬ G.Adj v s := by
  classical
  intro e
  have hsat := (r81_two_receivers_saturation hc hS h4 hz hp).2 hg v hv
  obtain ⟨_,hv7,a,ha,hL⟩ := mem_filter.mp hv
  have hma : a ∈ lowHits G v := by rw [hL]; simp
  have eva := ((mem_lowHits G v a).1 hma).1
  have hne (w : V) (hw : w ∈ privateCubicSupports G) : w ≠ a ∧ w ≠ s := by
    have hw7 := (r76_private_cubic_owner hw).1
    exact ⟨fun he => by rw [he] at hw7; omega,fun he => by rw [he] at hw7; omega⟩
  let A := (privateCubicSupports G).filter (G.Adj v)
  have hA : A.card = 6 := by rw [r35c_neighboursIn_card] at hsat; change (A.card:ℤ) = 6 at hsat; omega
  have haA : a ∉ A := fun h => (hne a (mem_filter.mp h).1).1 rfl
  have hsA : s ∉ A := fun h => (hne s (mem_filter.mp h).1).2 rfl
  have hsa : s ≠ a := by intro h; rw [h] at hs; omega
  have hsub : insert s (insert a A) ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_insert.mp hw with he | hw
    · subst w; exact (G.mem_neighborFinset v s).2 e
    · rcases mem_insert.mp hw with he | hw
      · subst w; exact (G.mem_neighborFinset v a).2 eva
      · exact (G.mem_neighborFinset v w).2 (mem_filter.mp hw).2
  have hh := card_le_card hsub
  rw [card_insert_of_notMem (show s ∉ insert a A by simp [hsa,hsA]),
    card_insert_of_notMem haA,hA,SimpleGraph.card_neighborFinset_eq_degree,hv7] at hh
  omega

/-- R66 Q entrance: the full pool consists of cubic supports,
two private five receivers and common full supports of x,y.
No claim that the widecore classification producing this entrance
has already been proved. -/
structure AdjacentTail (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  root : FiveFiveRoot G x y
  no_four : ∀ v, G.degree v ≠ 4
  clean_zero : (ActualClean G).card = 0
  receivers_two : (ActualFiveReceivers G).card = 2
  common_small : ((fullNeighbours G x).filter (G.Adj y)).card ≤ 3
  pool : degreeClass G 7 = privateCubicSupports G ∪ ActualFiveReceivers G ∪
    (fullNeighbours G x).filter (G.Adj y)
  x_six : ∃ s, G.degree s = 6 ∧ G.Adj x s
  y_six : ∃ s, G.degree s = 6 ∧ G.Adj y s

namespace AdjacentTail
variable {x y : V} (T : AdjacentTail G x y)
include T

def common (_T : AdjacentTail G x y) : Finset V := (fullNeighbours G x).filter (G.Adj y)

theorem six_full_pool (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (hmark : G.Adj x s ∨ G.Adj y s) :
    fullNeighbours G s ⊆ ActualFiveReceivers G ∪ T.common := by
  classical
  have hm : s ∈ MarkedSix G := by
    rcases hmark with h | h
    · exact mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs,x,T.root.dx,h.symm⟩
    · exact mem_filter.mpr ⟨(mem_degreeClass G s 6).2 hs,y,T.root.dy,h.symm⟩
  intro w hw
  obtain ⟨e,hw7⟩ := (mem_fullNeighbours G s w).1 hw
  have hwQ := (mem_degreeClass G w 7).2 hw7
  rw [T.pool] at hwQ
  rcases mem_union.mp hwQ with h | h
  · rcases mem_union.mp h with hL | hR
    · exact (r81_no_mark_to_L hc hS T.no_four T.clean_zero T.receivers_two hL hm e.symm).elim
    · exact mem_union_left _ hR
  · exact mem_union_right _ h

theorem pair_mark_vacant (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s : V} (hs : G.degree s = 6) (hmark : G.Adj x s ∨ G.Adj y s) :
    T.root.UniversalVacancy s := by
  classical
  have hf : 3 ≤ (fullNeighbours G s).card := by
    rcases hmark with h | h
    · have hh := full_count_val G hc h.symm
      rw [r77_five_full_count_eq] at hh
      have h5 := T.root.dx
      omega
    · have hh := full_count_val G hc h.symm
      rw [r77_five_full_count_eq] at hh
      have h5 := T.root.dy
      omega
  obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show (ActualFiveReceivers G).card < (fullNeighbours G s).card by rw [T.receivers_two]; omega)
  have hwP := (mem_union.mp (T.six_full_pool hc hS hs hmark hw)).resolve_left hn
  obtain ⟨hwF,eyw⟩ := mem_filter.mp hwP
  have exw := (mem_fullNeighbours G x w).1 hwF
  have esw := (mem_fullNeighbours G s w).1 hw
  have hsx : s ≠ x := by intro h; rw [h,T.root.dx] at hs; omega
  have hsy : s ≠ y := by intro h; rw [h,T.root.dy] at hs; omega
  rcases hmark with h | h
  · exact T.root.triangle_vacancy_left hc hsy eyw.ne.symm (by omega) h exw.1 esw.1
  · exact T.root.triangle_vacancy hc hsx exw.1.ne.symm (by omega) h eyw esw.1

theorem pair_mark_unique (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {s t : V} (hs : G.degree s = 6) (ht : G.degree t = 6)
    (hsm : G.Adj x s ∨ G.Adj y s) (htm : G.Adj x t ∨ G.Adj y t) : s = t := by
  have hdx := T.root.dx
  have hdy := T.root.dy
  exact T.root.universal_unique hc
    (by intro h; rw [h] at hs; omega) (by intro h; rw [h] at hs; omega)
    (by intro h; rw [h] at ht; omega) (by intro h; rw [h] at ht; omega)
    hs ht (T.pair_mark_vacant hc hS hs hsm) (T.pair_mark_vacant hc hS ht htm)

/-- Q with at least two cubic owners: actual receiver saturation
and unique common mark leave at most three possible full neighbours. -/
theorem two_cubics_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : 2 ≤ (degreeClass G 3).card) : False := by
  classical
  have h := r81_two_receivers_saturation hc hS T.no_four T.clean_zero T.receivers_two
  have hg2 : (degreeClass G 3).card = 2 := by omega
  obtain ⟨s,hs,ex⟩ := T.x_six
  obtain ⟨t,ht,ey⟩ := T.y_six
  have he := T.pair_mark_unique hc hS hs ht (.inl ex) (.inr ey)
  subst t
  have hfull := T.root.common_six_four_full hc hs ex ey
  have hsub : fullNeighbours G s ⊆ T.common := by
    intro v hv
    rcases mem_union.mp (T.six_full_pool hc hS hs (.inl ex) hv) with h | h
    · exact (r81_saturated_receiver_no_six hc hS T.no_four T.clean_zero T.receivers_two hg2 h hs
        ((mem_fullNeighbours G s v).1 hv).1.symm).elim
    · exact h
  have hh := card_le_card hsub
  have hcap := T.common_small
  change T.common.card ≤ 3 at hcap
  omega

/-- All Q entrances with a cubic reduce to exactly one cubic and
a unique common mark. This is a strict reduction, not Q closure. -/
theorem remaining_profile (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : 0 < (degreeClass G 3).card) :
    (degreeClass G 3).card = 1 ∧
      ∃ s, G.degree s = 6 ∧ G.Adj x s ∧ G.Adj y s ∧
        (fullNeighbours G s).card = 4 ∧
        ∀ t, G.degree t = 6 → (G.Adj x t ∨ G.Adj y t) → t = s := by
  have hg1 : (degreeClass G 3).card = 1 := by
    by_contra hn
    exact T.two_cubics_impossible hc hS (by omega)
  obtain ⟨s,hs,ex⟩ := T.x_six
  obtain ⟨t,ht,ey⟩ := T.y_six
  have he := T.pair_mark_unique hc hS hs ht (.inl ex) (.inr ey)
  subst t
  exact ⟨hg1,s,hs,ex,ey,T.root.common_six_four_full hc hs ex ey,
    fun t ht' hm => T.pair_mark_unique hc hS ht' hs hm (.inl ex)⟩

end AdjacentTail
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r81_two_receivers_saturation
#print axioms Main7A2.AuditSpecial.r81_no_mark_to_L
#print axioms Main7A2.AuditSpecial.r81_saturated_receiver_no_six
#print axioms Main7A2.AuditSpecial.AdjacentTail.pair_mark_unique
#print axioms Main7A2.AuditSpecial.AdjacentTail.two_cubics_impossible
#print axioms Main7A2.AuditSpecial.AdjacentTail.remaining_profile
