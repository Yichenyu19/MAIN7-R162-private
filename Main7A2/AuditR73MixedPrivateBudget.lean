import Main7A2.AuditR72FourCubicSaturation
import Main7A2.R40CQuarticOwnerCounting
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r73_quartic_support_sum :
    (∑ v ∈ degreeClass G 4, ((PrivateFourSlots G v).card:ℚ)) =
      ((PrivateQuarticSupports G).card:ℚ) := by
  classical
  let O := degreeClass G 4
  let Q := PrivateQuarticSupports G
  have hO : edgesBetween G O Q = ∑ v ∈ O, ((PrivateFourSlots G v).card:ℤ) := by
    unfold edgesBetween
    apply sum_congr rfl
    intro v hv
    rw [r35c_neighboursIn_card,← r40c_private_four_slots_eq G ((mem_degreeClass G v 4).1 hv)]
  have hQ : edgesBetween G Q O = (Q.card:ℤ) := by
    unfold edgesBetween
    have h (w : V) (hw : w ∈ Q) : neighboursIn G O w = 1 := by
      obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hw
      have hm : z ∈ lowHits G w := by rw [hL]; simp
      have e := ((mem_lowHits G w z).1 hm).1
      have he : O.filter (G.Adj w) = {z} := by
        ext v
        rw [mem_singleton]
        constructor
        · intro hv
          obtain ⟨hvO,ev⟩ := mem_filter.mp hv
          have hv4 := (mem_degreeClass G v 4).1 hvO
          have hm := (mem_lowHits G w v).2 ⟨ev,by omega⟩
          rw [hL,mem_singleton] at hm
          exact hm
        · intro hv
          subst v
          exact mem_filter.mpr ⟨(mem_degreeClass G z 4).2 hz,e⟩
      rw [r35c_neighboursIn_card,he,card_singleton]
      norm_num
    rw [sum_congr rfl h]
    simp
  have he := edgesBetween_comm G O Q
  have hi : (∑ v ∈ O, ((PrivateFourSlots G v).card:ℤ)) = (Q.card:ℤ) := by omega
  exact_mod_cast hi

theorem r73_two_receivers_quartic_charge (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2)
    {v : V} (hv : G.degree v = 4) :
    clmzCharge G v = ((PrivateFourSlots G v).card:ℚ)/2 := by
  classical
  let F := fullNeighbours G v
  let P := PrivateFourSlots G v
  let H := HalfFourSlots G v
  have hf : F.card = 4 := r71_no_clean_quartic_all_full hc hS hz hv
  have hi := four_weighted_capacity_identity hc hv
    (fun u eu hu => r44c_no_tight45 G hc hS hv hu eu)
  change clmzCharge G v = -2 + (F.card:ℚ)/3 + 2*(P.card:ℚ)/3 + (H.card:ℚ)/6 at hi
  have hb := r43c_ordinary_joint_budget G hc hS
  have h5 := aggregate_five_payment_all hc (all_C5_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hp] at h5
  rw [hz] at hb
  norm_num at h5 hb
  have hvsum := single_le_sum (f := clmzCharge G)
    (fun u _ => r68_ordinary_nonneg hc hS u) ((mem_degreeClass G v 4).2 hv)
  have hcap : clmzCharge G v ≤ 1 := by linarith
  have hn (w : V) (hw : w ∈ F) : (lowHits G w).card ≤ 2 := by
    by_contra hn
    have hsub : F.erase w ⊆ P := by
      intro u hu
      obtain ⟨hun,huF⟩ := mem_erase.mp hu
      have hh := r39c_four_saturated_all_other_private hc hv hw (by omega) u huF hun
      exact mem_filter.mpr ⟨huF,by rw [hh,card_singleton]⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem hw,hf] at hh
    have hq : (3:ℚ) ≤ P.card := by exact_mod_cast hh
    have hH : (0:ℚ) ≤ H.card := by positivity
    rw [hf] at hi
    linarith
  have hU : P ∪ H = F := by
    ext w
    constructor
    · intro hw
      rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).1
    · intro hw
      have hlo := (four_full_low_card hc hv hw).1
      have hhi := hn w hw
      have he : (lowHits G w).card = 1 ∨ (lowHits G w).card = 2 := by omega
      rcases he with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,he⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw,he⟩)
  have hdis : Disjoint P H := by
    apply disjoint_left.mpr
    intro w hw ht
    have h1 := (mem_filter.mp hw).2
    have h2 := (mem_filter.mp ht).2
    omega
  have hs := congrArg Finset.card hU
  rw [card_union_of_disjoint hdis,hf] at hs
  have hq : (P.card:ℚ) + H.card = 4 := by exact_mod_cast hs
  rw [hf] at hi
  change clmzCharge G v = (P.card:ℚ)/2
  linarith

/-- Two five receivers and no clean points leave at most two
private quartic supports; if both are used, all five slack vanishes. -/
theorem r73_two_receivers_joint_private_budget (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2) :
    ((PrivateQuarticSupports G).card:ℚ)/2 +
      (∑ v ∈ FiveVertices G, WeightedFiveSlack G v) ≤ 1 := by
  classical
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz] at hb
  norm_num at hb
  have h4 : (∑ v ∈ degreeClass G 4, clmzCharge G v) =
      ((PrivateQuarticSupports G).card:ℚ)/2 := by
    calc
      _ = ∑ v ∈ degreeClass G 4, ((PrivateFourSlots G v).card:ℚ)/2 := by
        apply sum_congr rfl
        intro v hv
        exact r73_two_receivers_quartic_charge hc hS hz hp ((mem_degreeClass G v 4).1 hv)
      _ = _ := by rw [← Finset.sum_div,r73_quartic_support_sum]
  have h5 := weighted_five_slack_sum hc (all_C5_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hp] at h5
  norm_num at h5
  linarith

theorem r73_two_receivers_four_cubic_quartic_min (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 0)
    (hp : (ActualFiveReceivers G).card = 2)
    (hg : (degreeClass G 3).card = 4) :
    2 ≤ (PrivateQuarticSupports G).card := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  let D := DeficientCubicSupports G
  have hz0 : ActualClean G = ∅ := card_eq_zero.mp hz
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hL : L.card = 12 := by
    have h := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
    rw [r67_C_empty_low_excess hc hS,card_empty,hg] at h
    change L.card + 0 = 3*4 at h
    omega
  have hP : edgesBetween G P L ≤ 12 := by
    unfold edgesBetween
    have h := sum_le_sum (s := P) (fun w hw => private_five_full_slots hL7 hw)
    simp only [sum_const,nsmul_eq_mul] at h
    change P.card = 2 at hp
    rw [hp] at h
    omega
  have hlow (y : V) (hy : y ∈ L) : 1 ≤ neighboursIn G P y := by
    have h := r35c_private_cubic_receiver G hc hy
    rw [hz0,empty_union] at h
    exact h
  have hsum : ∑ y ∈ L, neighboursIn G P y ≤ 12 := by
    change edgesBetween G L P ≤ 12
    rw [edgesBetween_comm G L P]
    exact hP
  have heq (y : V) (hy : y ∈ L) : neighboursIn G P y = 1 := by
    have h := single_le_sum (s := L) (f := fun w => neighboursIn G P w - 1)
      (fun w hw => sub_nonneg.mpr (hlow w hw)) hy
    rw [sum_sub_distrib] at h
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    have hh := hlow y hy
    omega
  have hDL : D = L := by
    apply Subset.antisymm (filter_subset _ _)
    intro y hy
    refine mem_filter.mpr ⟨hy,?_⟩
    rw [hz0,empty_union]
    change neighboursIn G P y < 2
    rw [heq y hy]
    decide
  have h := r40c_deficit_quartic_capacity G hc hS
  change D.card ≤ 6*(PrivateQuarticSupports G).card at h
  rw [hDL,hL] at h
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r73_quartic_support_sum
#print axioms Main7A2.AuditSpecial.r73_two_receivers_quartic_charge
#print axioms Main7A2.AuditSpecial.r73_two_receivers_joint_private_budget
#print axioms Main7A2.AuditSpecial.r73_two_receivers_four_cubic_quartic_min
