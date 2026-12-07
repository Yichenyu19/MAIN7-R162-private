import Main7A2.AuditR71QuarticReceiverMargin
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r71_double_receiver_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2)
    (hn4 : ∀ w v, G.degree w = 7 → G.degree v = 4 → lowHits G w ≠ {v}) :
    6*(degreeClass G 3).card ≤ 7*(ActualClean G).card + 6*(ActualFiveReceivers G).card := by
  classical
  let L := privateCubicSupports G
  let Z := ActualClean G
  let P := ActualFiveReceivers G
  let R := Z ∪ P
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hLrecv (y : V) (hy : y ∈ L) : 2 ≤ neighboursIn G R y := by
    have hh := (mem_filter.mp (mem_sdiff.mp hy).1).2
    rw [r35c_neighboursIn_card] at hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
    obtain ⟨hx3,eyx⟩ := mem_filter.mp hx
    exact AuditReceiver.General.r38c_two_receivers_of_no_private_four hc eyx.symm
      ((mem_degreeClass G x 3).1 hx3) (hL7 y hy)
      (fun v h => by have hh := r68_ordinary_min_degree hc hS v; omega) hn4
  have hleft : 2*(L.card:ℤ) ≤ edgesBetween G L R := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun y hy => hLrecv y hy)
    simpa [mul_comm] using h
  have hZ : edgesBetween G Z L ≤ 7*(Z.card:ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7:ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : L.filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  have hP : edgesBetween G P L ≤ 6*(P.card:ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ P, (6:ℤ) :=
        sum_le_sum (fun w hw => private_five_full_slots hL7 hw)
      _ = _ := by simp [mul_comm]
  have hright : edgesBetween G R L = edgesBetween G Z L + edgesBetween G P L := by
    unfold edgesBetween R
    exact sum_union actual_receiver_disjoint
  have he := edgesBetween_comm G L R
  have hcard := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hcard
  change L.card + 0 = 3*(degreeClass G 3).card at hcard
  change 6*(degreeClass G 3).card ≤ 7*Z.card + 6*P.card
  omega

/-- All low-excess counterexamples have at most four cubic vertices. -/
theorem r71_ordinary_cubic_le_four (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) : (degreeClass G 3).card ≤ 4 := by
  have hb := r43c_ordinary_private_five_budget G hc hS
  have hr := r68_ordinary_cubic_receiver_count hc hS
  by_contra hn
  by_cases hp : (ActualFiveReceivers G).card = 4
  · exact hn (r70_four_receivers_cubic_le_four hc hS hp)
  have hcases : ((ActualClean G).card = 0 ∧ (ActualFiveReceivers G).card = 3) ∨
      ((ActualClean G).card = 1 ∧ (ActualFiveReceivers G).card = 2) := by omega
  rcases hcases with ⟨hz,hp3⟩ | ⟨hz,hp2⟩
  · have hd := r71_double_receiver_budget hc hS
      (fun _ _ hw hv => r71_three_receivers_no_private_four hc hS hz hp3 hw hv)
    omega
  · have hd := r71_double_receiver_budget hc hS
      (fun _ _ hw hv => r71_one_clean_two_receivers_no_private_four hc hS hz hp2 hw hv)
    omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r71_double_receiver_budget
#print axioms Main7A2.AuditSpecial.r71_ordinary_cubic_le_four
