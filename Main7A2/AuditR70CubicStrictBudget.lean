import Main7A2.AuditR69EightCubicFiveProfile
import Main7A2.R40CLocalDoubleReceiver
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Four private five receivers exhaust the ordinary charge budget. -/
theorem r70_four_receivers_quartic_zero (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4)
    {v : V} (hv : G.degree v = 4) : clmzCharge G v = 0 := by
  classical
  have hb := r43c_ordinary_joint_budget G hc hS
  have h5 := aggregate_five_payment_all hc (all_C5_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hp] at h5
  norm_num at h5
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hn := r68_ordinary_nonneg hc hS
  have hvsum := single_le_sum (f := clmzCharge G)
    (fun w _ => hn w) ((mem_degreeClass G v 4).2 hv)
  linarith [hn v]

theorem r70_four_receivers_no_private_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4)
    {w v : V} (hw : G.degree w = 7) (hv : G.degree v = 4) :
    lowHits G w ≠ {v} := by
  classical
  intro hL
  have hvL : v ∈ lowHits G w := by rw [hL]; simp
  have e := ((mem_lowHits G w v).1 hvL).1.symm
  have hwP : w ∈ PrivateFourSlots G v :=
    mem_filter.mpr ⟨(mem_fullNeighbours G v w).2 ⟨e,hw⟩,by rw [hL,card_singleton]⟩
  have h4 := r70_four_receivers_quartic_zero hc hS hp hv
  have hn5 : ∀ u, G.Adj v u → G.degree u ≠ 5 := by
    intro u eu hu
    exact r44c_no_tight45 G hc hS hv hu eu
  obtain ⟨hf,_⟩ := r40c_small_private_four_two_full G hc hv hn5 ⟨w,hwP⟩ (by rw [h4]; norm_num)
  obtain ⟨s,hsN,hsF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G v).card < (G.neighborFinset v).card by
      rw [hf,SimpleGraph.card_neighborFinset_eq_degree,hv]; decide)
  have es := (G.mem_neighborFinset v s).1 hsN
  have hsum := critical_adj_degree_sum G hc es
  have hmax := hc.max_degree_le s
  have hs5 := hn5 s es
  have hs7 : G.degree s ≠ 7 := fun h => hsF ((mem_fullNeighbours G v s).2 ⟨es,h⟩)
  have hs6 : G.degree s = 6 := by omega
  have hclean := r39c_two_full_quartic_six_has_clean G hc hv hs6 es hf
  have hz := r43c_ordinary_private_five_budget G hc hS
  have hz0 : (ActualClean G).card = 0 := by omega
  have he := card_eq_zero.mp hz0
  rw [he,r35c_neighboursIn_card] at hclean
  simp at hclean

theorem r70_four_receivers_cubic_le_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4) :
    (degreeClass G 3).card ≤ 4 := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  have hz := r43c_ordinary_private_five_budget G hc hS
  have hz0 : (ActualClean G).card = 0 := by omega
  have he := card_eq_zero.mp hz0
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hLrecv (y : V) (hy : y ∈ L) : 2 ≤ neighboursIn G P y := by
    have hh := (mem_filter.mp (mem_sdiff.mp hy).1).2
    rw [r35c_neighboursIn_card] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
    obtain ⟨hx3,eyx⟩ := mem_filter.mp hx
    have h := AuditReceiver.General.r38c_two_receivers_of_no_private_four hc eyx.symm
      ((mem_degreeClass G x 3).1 hx3) (hL7 y hy)
      (fun v h => by have hh := r68_ordinary_min_degree hc hS v; omega)
      (fun w z hw hz => r70_four_receivers_no_private_four hc hS hp hw hz)
    rw [he,empty_union] at h
    exact h
  have hleft : 2*(L.card:ℤ) ≤ edgesBetween G L P := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun y hy => hLrecv y hy)
    simpa [mul_comm] using h
  have hright : edgesBetween G P L ≤ 6*(P.card:ℤ) := by
    unfold edgesBetween
    have h := sum_le_sum (s := P) (fun w hw => private_five_full_slots hL7 hw)
    simpa [mul_comm] using h
  rw [edgesBetween_comm G L P] at hleft
  have hcard := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hcard
  change L.card + 0 = 3*(degreeClass G 3).card at hcard
  change P.card = 4 at hp
  omega

/-- Strict improvement on R68: neither seven nor eight cubics
can occur in any low-excess SevenCritical graph. -/
theorem r70_ordinary_cubic_le_six (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) : (degreeClass G 3).card ≤ 6 := by
  have hb := r43c_ordinary_private_five_budget G hc hS
  have hrecv := r68_ordinary_cubic_receiver_count hc hS
  by_contra hn
  have hp : (ActualFiveReceivers G).card = 4 := by omega
  have h := r70_four_receivers_cubic_le_four hc hS hp
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r70_four_receivers_quartic_zero
#print axioms Main7A2.AuditSpecial.r70_four_receivers_no_private_four
#print axioms Main7A2.AuditSpecial.r70_four_receivers_cubic_le_four
#print axioms Main7A2.AuditSpecial.r70_ordinary_cubic_le_six
