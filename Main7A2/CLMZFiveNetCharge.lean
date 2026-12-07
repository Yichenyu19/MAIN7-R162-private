import Main7A2.CLMZOrdinaryCharge

open Main7 Finset
open scoped BigOperators
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable def clmzNet (x w : V) : ℚ :=
  clmzSend G w x - clmzSend G x w

theorem clmzCharge_eq_net (x : V) :
    clmzCharge G x = (G.degree x : ℚ) - 6 + ∑ w, clmzNet G x w := by
  unfold clmzCharge clmzNet
  rw [Finset.sum_sub_distrib]
  ring

/-- Add independent physical payments, with all other net credits
explicitly required nonnegative. -/
theorem clmzCharge_lower_disjoint (x : V) (A B : Finset V)
    (hdis : Disjoint A B) (a b : ℚ)
    (hA : ∀ w ∈ A, a ≤ clmzNet G x w)
    (hB : ∀ w ∈ B, b ≤ clmzNet G x w)
    (hother : ∀ w ∉ A ∪ B, 0 ≤ clmzNet G x w) :
    (G.degree x : ℚ) - 6 + (A.card : ℚ)*a + (B.card : ℚ)*b ≤ clmzCharge G x := by
  classical
  have hsumA : (A.card : ℚ)*a ≤ ∑ w ∈ A, clmzNet G x w := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hA
  have hsumB : (B.card : ℚ)*b ≤ ∑ w ∈ B, clmzNet G x w := by
    simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hB
  have hsub : (∑ w ∈ A ∪ B, clmzNet G x w) ≤ ∑ w, clmzNet G x w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ hw => hother w hw)
  rw [Finset.sum_union hdis] at hsub
  rw [clmzCharge_eq_net]
  linarith

noncomputable def fullNeighbours (x : V) : Finset V := by
  classical
  exact (G.neighborFinset x).filter (fun w => G.degree w = 7)

theorem mem_fullNeighbours (x w : V) :
    w ∈ fullNeighbours G x ↔ G.Adj x w ∧ G.degree w = 7 := by
  classical
  simp [fullNeighbours]

theorem fullNeighbours_card_le (x : V) :
    (fullNeighbours G x).card ≤ G.degree x := by
  classical
  unfold fullNeighbours
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_filter_le _ _

/-- Nonfull neighbours cannot debit a five-vertex unless they are
quartic. The R4 return payment goes only to actual full C vertices. -/
theorem five_net_outside_full_nonneg {x w : V} (hx : G.degree x = 5)
    (h4 : ∀ v, G.Adj x v → G.degree v ≠ 4)
    (hw : w ∉ fullNeighbours G x) :
    0 ≤ clmzNet G x w := by
  classical
  have hsend : clmzSend G x w = 0 := by
    by_cases e : G.Adj x w
    · have h7 : G.degree w ≠ 7 := fun h => hw ((mem_fullNeighbours G x w).2 ⟨e,h⟩)
      have hnC : w ∉ clmzC G := fun h => h7 ((mem_clmzC G w).1 h).1
      simp [clmzSend,e,hx,hnC,h4 w e]
    · simp [clmzSend,e]
  unfold clmzNet
  rw [hsend,sub_zero]
  exact clmzSend_nonneg G w x

/-- On a 5--7 edge the net credit equals one when the full endpoint
has exactly one low neighbour. -/
theorem five_full_private_net (hc : SevenCritical G) {x y : V}
    (hx : G.degree x = 5) (hy : G.degree y = 7) (e : G.Adj x y)
    (h1 : (lowHits G y).card = 1) :
    clmzNet G x y = 1 := by
  classical
  have hnC : y ∉ clmzC G := by
    intro h
    obtain ⟨_,u,z,huz,eu,hu,ez,hz⟩ := (mem_clmzC G y).1 h
    have hsub : ({u,z} : Finset V) ⊆ lowHits G y := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact (mem_lowHits G y _).2 ⟨eu,by omega⟩
      · exact (mem_lowHits G y _).2 ⟨ez,hz⟩
    have hcard := Finset.card_le_card hsub
    simp [huz,h1] at hcard
  unfold clmzNet
  rw [five_to_full_payment G hx hy e,full_low_payment G hc hy e.symm (Or.inr hx)]
  norm_num [hnC,h1]

/-- Two-low supports give a half unit unless the R4 return payment
is present; even in that case the net is at least 3/8. -/
theorem five_full_net_ge_three_eighths (hc : SevenCritical G) {x y : V}
    (hx : G.degree x = 5) (hy : G.degree y = 7) (e : G.Adj x y)
    (hcap : (lowHits G y).card ≤ 2) :
    (3:ℚ)/8 ≤ clmzNet G x y := by
  classical
  unfold clmzNet
  rw [five_to_full_payment G hx hy e,full_low_payment G hc hy e.symm (Or.inr hx)]
  have hm := (mem_lowHits G y x).2 ⟨e.symm,by omega⟩
  have hp := Finset.card_pos.mpr (show (lowHits G y).Nonempty from ⟨x,hm⟩)
  have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 := by omega
  rcases hcases with h | h <;> by_cases hC : y ∈ clmzC G <;> norm_num [h,hC]

theorem five_full_net_ge_half_of_not_C (hc : SevenCritical G) {x y : V}
    (hx : G.degree x = 5) (hy : G.degree y = 7) (e : G.Adj x y)
    (hcap : (lowHits G y).card ≤ 2) (hnC : y ∉ clmzC G) :
    (1:ℚ)/2 ≤ clmzNet G x y := by
  classical
  unfold clmzNet
  rw [five_to_full_payment G hx hy e,full_low_payment G hc hy e.symm (Or.inr hx)]
  have hm := (mem_lowHits G y x).2 ⟨e.symm,by omega⟩
  have hp := Finset.card_pos.mpr (show (lowHits G y).Nonempty from ⟨x,hm⟩)
  have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 := by omega
  rcases hcases with h | h <;> norm_num [h,hnC]

/-- Exact subset receipt bound for five-vertices with no quartic
neighbour. Each good support has at most three low neighbours. -/
theorem five_charge_ge_good (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 5) (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (A : Finset V) (hA : A ⊆ fullNeighbours G x)
    (hgood : ∀ w ∈ A, (lowHits G w).card ≤ 3) :
    -1 + ((fullNeighbours G x).card : ℚ)/4 + (A.card : ℚ)/12 ≤ clmzCharge G x := by
  classical
  let B := fullNeighbours G x \ A
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro w hw hB
    exact (Finset.mem_sdiff.mp hB).2 hw
  have he : A ∪ B = fullNeighbours G x := by
    ext w
    simp only [B,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact hA h
      · exact h.1
    · intro h
      by_cases hh : w ∈ A
      · exact Or.inl hh
      · exact Or.inr ⟨h,hh⟩
  have hsum := clmzCharge_lower_disjoint G x A B hdis (1/3) (1/4)
    (fun w hw => by
      obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 (hA hw)
      exact five_full_net_ge_third G hc hx h7 e (hgood w hw))
    (fun w hw => by
      obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 (Finset.mem_sdiff.mp hw).1
      exact five_full_net_ge_quarter G hc hx h7 e)
    (fun w hw => five_net_outside_full_nonneg G hx h4 (by rwa [he] at hw))
  have hcard : (fullNeighbours G x).card = A.card + B.card := by
    rw [← he,Finset.card_union_of_disjoint hdis]
  have hcardQ : ((fullNeighbours G x).card : ℚ) = (A.card : ℚ) + (B.card : ℚ) := by
    exact_mod_cast hcard
  rw [hx] at hsum
  push_cast at hsum
  linarith

theorem five_charge_all_full (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 5) (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (hfull : (fullNeighbours G x).card = 5) :
    (1:ℚ)/4 ≤ clmzCharge G x := by
  have h := five_charge_ge_good G hc hx h4 ∅ (Finset.empty_subset _) (by simp)
  rw [hfull] at h
  norm_num at h
  exact h

theorem five_charge_four_full_two_good (hc : SevenCritical G) {x : V}
    (hx : G.degree x = 5) (h4 : ∀ w, G.Adj x w → G.degree w ≠ 4)
    (hfull : 4 ≤ (fullNeighbours G x).card)
    (A : Finset V) (hA : A ⊆ fullNeighbours G x) (hcard : 2 ≤ A.card)
    (hgood : ∀ w ∈ A, (lowHits G w).card ≤ 3) :
    (1:ℚ)/6 ≤ clmzCharge G x := by
  have h := five_charge_ge_good G hc hx h4 A hA hgood
  have h1 : (4:ℚ) ≤ ((fullNeighbours G x).card : ℚ) := by exact_mod_cast hfull
  have h2 : (2:ℚ) ≤ (A.card : ℚ) := by exact_mod_cast hcard
  linarith

end Main7A2
