import Main7A2.AuditC5PhysicalGateway
import Main7A2.Tight45Charge

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def CNeighbours (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (clmzC G).filter (G.Adj x)

def PNeighbours (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : Finset V :=
  (ActualFiveReceivers G).filter (G.Adj x)

def FiveAdjusted (G : SimpleGraph V) [DecidableRel G.Adj] (x w : V) : ℚ :=
  clmzNet G x w - (if w ∈ CNeighbours G x then 1/8 else 0) -
    (if w ∈ PNeighbours G x then 1/2 else 0)

theorem five_receiver_not_C {w : V} (hw : FiveReceiver G w) :
    w ∉ clmzC G := by
  classical
  obtain ⟨h7,z,hz,hL⟩ := hw
  intro h
  obtain ⟨_,u,v,huv,eu,hu,ev,hv⟩ := (mem_clmzC G w).1 h
  have hm := (mem_lowHits G w u).2 ⟨eu,by omega⟩
  rw [hL,mem_singleton] at hm
  rw [hm,hz] at hu
  omega

theorem adjusted_full_ge_quarter (hc : SevenCritical G)
    {x w : V} (hx : G.degree x = 5) (hw : w ∈ fullNeighbours G x) :
    (1:ℚ)/4 ≤ FiveAdjusted G x w := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 hw
  by_cases hp : w ∈ ActualFiveReceivers G
  · have hP := (mem_filter.mp hp).2
    have hnC := five_receiver_not_C hP
    obtain ⟨_,z,_,hL⟩ := hP
    have hnet := five_full_private_net G hc hx h7 e (by rw [hL,card_singleton])
    norm_num [FiveAdjusted,CNeighbours,PNeighbours,e,hp,hnC,hnet]
  · by_cases hC : w ∈ clmzC G
    · obtain ⟨_,u,v,_,ewu,hu,_,_⟩ := (mem_clmzC G w).1 hC
      have hcap := full_lowHits_bound G hc h7 ewu
      have hnet := five_full_net_ge_three_eighths G hc hx h7 e (by omega)
      simp [FiveAdjusted,CNeighbours,PNeighbours,e,hp,hC]
      linarith
    · have hnet := five_full_net_ge_quarter G hc hx h7 e
      simpa [FiveAdjusted,CNeighbours,PNeighbours,e,hp,hC,clmzNet] using hnet

theorem adjusted_full_ge_half (hc : SevenCritical G)
    {x w : V} (hx : G.degree x = 5) (hw : w ∈ fullNeighbours G x)
    (hcap : (lowHits G w).card ≤ 2) (hnC : w ∉ clmzC G) :
    (1:ℚ)/2 ≤ FiveAdjusted G x w := by
  classical
  obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 hw
  by_cases hp : w ∈ ActualFiveReceivers G
  · obtain ⟨_,_,z,_,hL⟩ := mem_filter.mp hp
    have hnet := five_full_private_net G hc hx h7 e (by rw [hL,card_singleton])
    norm_num [FiveAdjusted,CNeighbours,PNeighbours,e,hp,hnC,hnet]
  · simpa [FiveAdjusted,CNeighbours,PNeighbours,e,hp,hnC] using
      five_full_net_ge_half_of_not_C G hc hx h7 e hcap hnC

theorem adjusted_outside_full {x w : V} (hw : w ∉ fullNeighbours G x) :
    FiveAdjusted G x w = clmzNet G x w := by
  classical
  have hc : w ∉ CNeighbours G x := by
    intro h
    obtain ⟨hC,e⟩ := mem_filter.mp h
    exact hw ((mem_fullNeighbours G x w).2 ⟨e,((mem_clmzC G w).1 hC).1⟩)
  have hp : w ∉ PNeighbours G x := by
    intro h
    obtain ⟨hP,e⟩ := mem_filter.mp h
    exact hw ((mem_fullNeighbours G x w).2 ⟨e,((mem_filter.mp hP).2).1⟩)
  simp [FiveAdjusted,hc,hp]

theorem five_adjusted_charge_identity {x : V} (hx : G.degree x = 5) :
    clmzCharge G x - (CNeighbours G x).card / (8:ℚ) -
        (PNeighbours G x).card / (2:ℚ) =
      -1 + ∑ w, FiveAdjusted G x w := by
  classical
  rw [clmzCharge_eq_net,hx]
  unfold FiveAdjusted
  simp_rw [sum_sub_distrib]
  rw [← sum_filter,← sum_filter]
  have he (S : Finset V) : (univ.filter (fun w => w ∈ S)) = S := by ext w; simp
  rw [he,he]
  simp only [sum_const,nsmul_eq_mul]
  norm_num
  ring

/-- No-quartic five-payment bound, with a precise remaining good
neighbour count. Four full neighbours suffice without any further
structural premise; three need one good, two need both good. -/
theorem five_payment_of_good_capacity (hc : SevenCritical G)
    {x : V} (hx : G.degree x = 5)
    (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (A : Finset V) (hA : A ⊆ fullNeighbours G x)
    (hgood : ∀ w ∈ A, (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)
    (hcount : 4 ≤ (fullNeighbours G x).card + A.card) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
      clmzCharge G x := by
  classical
  let F := fullNeighbours G x
  let B := F \ A
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    intro w hw hb
    exact (mem_sdiff.mp hb).2 hw
  have he : A ∪ B = F := by
    ext w
    simp only [B,mem_union,mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hA h
      · exact h.1
    · intro h
      by_cases hm : w ∈ A
      · exact .inl hm
      · exact .inr ⟨h,hm⟩
  have hA' : (A.card : ℚ)/2 ≤ ∑ w ∈ A, FiveAdjusted G x w := by
    have h := sum_le_sum (s := A) (fun w hw =>
      adjusted_full_ge_half hc hx (hA hw) (hgood w hw).1 (hgood w hw).2)
    simpa [div_eq_mul_inv] using h
  have hB' : (B.card : ℚ)/4 ≤ ∑ w ∈ B, FiveAdjusted G x w := by
    have h := sum_le_sum (s := B) (fun w hw =>
      adjusted_full_ge_quarter hc hx (mem_sdiff.mp hw).1)
    simpa [div_eq_mul_inv] using h
  have hsub : (∑ w ∈ A ∪ B, FiveAdjusted G x w) ≤ ∑ w, FiveAdjusted G x w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hw
    have hn : w ∉ F := by simpa only [he] using hw
    rw [adjusted_outside_full hn]
    exact five_net_outside_full_nonneg G hx h4 hn
  rw [sum_union hdis] at hsub
  have hcard : F.card = A.card + B.card := by rw [← he,card_union_of_disjoint hdis]
  have hN : 4 ≤ 2*A.card+B.card := by change 4 ≤ F.card + A.card at hcount; omega
  have hQ : (4:ℚ) ≤ 2*(A.card:ℚ)+(B.card:ℚ) := by exact_mod_cast hN
  have hI := five_adjusted_charge_identity hx
  linarith

theorem five_payment_four_full (hc : SevenCritical G)
    {x : V} (hx : G.degree x = 5)
    (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (hcount : 4 ≤ (fullNeighbours G x).card) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
      clmzCharge G x :=
  five_payment_of_good_capacity hc hx h4 ∅ (empty_subset _) (by simp) (by simpa using hcount)

/-- The tight 4--5 branch also has the required adjusted receipt
bound. Its single quartic debit is explicitly paid. -/
theorem five_payment_tight_45 (hc : SevenCritical G)
    {u x : V} (hu : G.degree u = 4) (hx : G.degree x = 5) (e : G.Adj u x) :
    (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
      clmzCharge G x := by
  classical
  let F := fullNeighbours G x
  have hF : F.card = 4 := by
    dsimp [F]
    rw [tight_fullNeighbours_eq_erase G hc e.symm (by omega) (by omega),
      card_erase_of_mem ((G.mem_neighborFinset x u).2 e.symm),
      SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hsumF : (2:ℚ) ≤ ∑ w ∈ F, FiveAdjusted G x w := by
    have h := sum_le_sum (s := F) (fun w hw => by
      obtain ⟨ew,hw7⟩ := (mem_fullNeighbours G x w).1 hw
      have hwu : w ≠ u := by intro h; rw [h,hu] at hw7; omega
      have hs := tight_support_low_subset G hc e (by omega) (by omega) ew hwu
      have hle := card_le_card hs
      have hc2 : ({u,x} : Finset V).card = 2 := by simp [e.ne]
      rw [hc2] at hle
      exact adjusted_full_ge_half hc hx hw hle (tight_45_support_no_C G hc hu hx e hw))
    norm_num [hF] at h
    exact h
  have huF : u ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G x u).1 h).2
    omega
  have huC : u ∉ clmzC G := by intro h; have h7 := ((mem_clmzC G u).1 h).1; omega
  have hU : FiveAdjusted G x u = -(1/2:ℚ) := by
    rw [adjusted_outside_full huF]
    unfold clmzNet
    rw [clmzSend_low_zero G (by omega : G.degree u ≤ 4)]
    norm_num [clmzSend,e.symm,hx,hu,huC]
  have hsub : (∑ w ∈ insert u F, FiveAdjusted G x w) ≤ ∑ w, FiveAdjusted G x w := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro w _ hw
    have hwu : w ≠ u := fun h => hw (by simp [h])
    have hwF : w ∉ F := fun h => hw (mem_insert_of_mem h)
    have hn : ¬ G.Adj x w := fun h => hwF ((mem_fullNeighbours G x w).2
      ⟨h,tight_other_neighbours_full G hc e.symm (by omega) h hwu⟩)
    rw [adjusted_outside_full hwF]
    unfold clmzNet
    have hn' : ¬ G.Adj w x := fun h => hn h.symm
    simp [clmzSend,hn,hn']
  rw [sum_insert huF,hU] at hsub
  have hI := five_adjusted_charge_identity hx
  linarith

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.five_receiver_not_C
#print axioms Main7A2.AuditSpecial.adjusted_full_ge_quarter
#print axioms Main7A2.AuditSpecial.adjusted_full_ge_half
#print axioms Main7A2.AuditSpecial.adjusted_outside_full
#print axioms Main7A2.AuditSpecial.five_adjusted_charge_identity
#print axioms Main7A2.AuditSpecial.five_payment_of_good_capacity
#print axioms Main7A2.AuditSpecial.five_payment_four_full
#print axioms Main7A2.AuditSpecial.five_payment_tight_45
