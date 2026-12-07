import Main7A2.R35CGeneralReceiverClosed
import Main7A2.R34CC5BudgetGateway
import Main7A2.AuditR56BalancedChargeClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r35c_neighboursIn_card (S : Finset V) (v : V) :
    neighboursIn G S v = ((S.filter (G.Adj v)).card : ℤ) := by
  unfold neighboursIn
  rw [← sum_filter]
  simp

theorem r35c_cubic_full_of_no_B (hc : SevenCritical G)
    (hB : clmzB G = ∅) (x y : V) (hx : G.degree x = 3) (e : G.Adj x y) :
    G.degree y = 7 := by
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le y
  by_contra h
  have hy : G.degree y = 6 := by omega
  have hm : y ∈ clmzB G := (mem_clmzB G y).2 ⟨hy,x,e.symm,hx⟩
  rw [hB] at hm
  simp at hm

theorem r35c_private_cubic_incidence (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (y : V) (hy : G.degree y = 7) :
    neighboursIn G (degreeClass G 3) y ≤ 1 := by
  classical
  rw [r35c_neighboursIn_card]
  have h : ((degreeClass G 3).filter (G.Adj y)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx s hs
    obtain ⟨hxC,eyx⟩ := mem_filter.mp hx
    obtain ⟨hsC,eys⟩ := mem_filter.mp hs
    by_contra hn
    exact r34c_no_double_cubic_C G hc hS ((mem_degreeClass G x 3).1 hxC) hy
      ((mem_degreeClass G s 3).1 hsC) (fun h => hn h.symm) eyx.symm eys
  exact_mod_cast h

theorem r35c_C_subset_cubicSupports :
    clmzC G ⊆ cubicSupports G := by
  classical
  intro y hy
  obtain ⟨hy7,x,z,hxz,eyx,hx,eyz,hz⟩ := (mem_clmzC G y).1 hy
  have hm : x ∈ (degreeClass G 3).filter (G.Adj y) :=
    mem_filter.mpr ⟨(mem_degreeClass G x 3).2 hx,eyx⟩
  have hpos := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj y)).Nonempty from ⟨x,hm⟩)
  refine mem_filter.mpr ⟨(mem_degreeClass G y 7).2 hy7,?_⟩
  rw [r35c_neighboursIn_card]
  omega

def privateCubicSupports : Finset V := cubicSupports G \ clmzC G

theorem r35c_private_cubic_slots (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hB : clmzB G = ∅) :
    (privateCubicSupports G).card + (clmzC G).card =
      3*(degreeClass G 3).card := by
  classical
  have he := cubic_support_card G (r35c_cubic_full_of_no_B G hc hB)
    (r35c_private_cubic_incidence G hc hS)
  unfold privateCubicSupports
  rw [card_sdiff_of_subset (r35c_C_subset_cubicSupports G),he]
  have h := card_le_card (r35c_C_subset_cubicSupports G)
  omega

theorem r35c_private_cubic_receiver (hc : SevenCritical G)
    {y : V} (hy : y ∈ privateCubicSupports G) :
    1 ≤ neighboursIn G (ActualClean G ∪ ActualFiveReceivers G) y := by
  classical
  obtain ⟨hyS,_⟩ := mem_sdiff.mp hy
  obtain ⟨hy7,hypos⟩ := mem_filter.mp hyS
  rw [r35c_neighboursIn_card] at hypos
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
  obtain ⟨hxC,eyx⟩ := mem_filter.mp hx
  obtain ⟨w,eyw,hw⟩ := AuditReceiver.General.cubic_full_has_receiver hc eyx.symm
    ((mem_degreeClass G x 3).1 hxC) ((mem_degreeClass G y 7).1 hy7)
  have hm : w ∈ (ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_union.mpr hw,eyw⟩
  have hpos := card_pos.mpr (show ((ActualClean G ∪ ActualFiveReceivers G).filter (G.Adj y)).Nonempty from ⟨w,hm⟩)
  rw [r35c_neighboursIn_card]
  omega

/-- The genuine joint slot bound, with no assumption that a cubic
owns at most one C centre. -/
theorem r35c_C5_joint_actual (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    2 * ((clmzC G).card : ℤ) + 3 * ((degreeClass G 3).card : ℤ) ≤
      7 * ((ActualClean G).card : ℤ) + 6 * ((ActualFiveReceivers G).card : ℤ) := by
  classical
  let L := privateCubicSupports G
  have hCL : Disjoint (clmzC G) L := by
    apply disjoint_left.mpr
    intro v hv hL
    exact (mem_sdiff.mp hL).2 hv
  have hL7 : ∀ y ∈ L, G.degree y = 7 := by
    intro y hy
    exact (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have h := C5_joint_receiver_budget hc (r34c_all_C5 hc hS) L hCL hL7
    (fun _ hy => r35c_private_cubic_receiver G hc hy)
  have hcard := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  change L.card + (clmzC G).card = 3*(degreeClass G 3).card at hcard
  omega

/-- General C5 budget now forces at most four clean vertices,
without a cubic-owner uniqueness premise. -/
theorem r35c_C5_clean_card_range (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty) :
    2 ≤ (ActualClean G).card ∧ (ActualClean G).card ≤ 4 := by
  have hbudget := r34c_C5_budget G hc hS hC
  have hslots := r35c_C5_joint_actual G hc hS hC
  have hcard := r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  have hZ := r34c_C5_clean_card_range G hc hS hC
  omega

end Main7A2
#print axioms Main7A2.r35c_private_cubic_slots
#print axioms Main7A2.r35c_private_cubic_receiver
#print axioms Main7A2.r35c_C5_joint_actual
#print axioms Main7A2.r35c_C5_clean_card_range
