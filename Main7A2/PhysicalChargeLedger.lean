import Main7A2.AdjacentParentPayment

open Main7 Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem sum_actual_parent_receipts :
    (∑ a ∈ parentSet G, ∑ d ∈ (donorSet G).filter (G.Adj a),
      (1 / ((allParentHits G d).card : ℚ))) = ((donorSet G).card : ℚ) := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ d ∈ donorSet G, (1 : ℚ) := by
      apply Finset.sum_congr rfl
      intro d hd
      have he : (parentSet G).filter (fun a => G.Adj a d) = allParentHits G d := by
        rw [allParentHits_eq_filter]
        ext a
        simp only [Finset.mem_filter]
        exact and_congr_right (fun _ => ⟨fun h => h.symm,fun h => h.symm⟩)
      obtain ⟨a,ha,hda⟩ := ((mem_donorSet G d).1 hd).2.2
      have hmem : a ∈ allParentHits G d := by
        rw [allParentHits_eq_filter]
        exact Finset.mem_filter.mpr ⟨ha,hda⟩
      have hn := Finset.card_pos.mpr (show (allParentHits G d).Nonempty from ⟨a,hmem⟩)
      have hnq : ((allParentHits G d).card : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt hn)
      rw [← Finset.sum_filter,he,Finset.sum_const,nsmul_eq_mul]
      field_simp
    _ = _ := by simp

theorem donor_card_charge_bound (hc : SevenCritical G)
    (charge : V → ℚ) (hpay : ParentReceipts G charge)
    (hnonneg : ∀ v, 0 ≤ charge v) (htotal : ∑ v, charge v ≤ 2) :
    (donorSet G).card ≤ 2 * (twoSet G).card + 2 := by
  classical
  have hsum := Finset.sum_le_sum (s := parentSet G) (fun a ha => hpay a ha)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    sum_actual_parent_receipts] at hsum
  have hsub : (∑ a ∈ parentSet G, charge a) ≤ ∑ a, charge a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => hnonneg v)
  have hcard := parentSet_card G hc
  have hcard' : ((parentSet G).card : ℚ) = 2 * ((twoSet G).card : ℚ) := by
    exact_mod_cast hcard
  have hbound : ((donorSet G).card : ℚ) ≤ 2 * ((twoSet G).card : ℚ) + 2 := by
    linarith
  exact_mod_cast hbound

theorem parentSet_independent_of_charge (hc : SevenCritical G)
    (hinter : NoInterpairEdges G) (charge : V → ℚ)
    (hpay : ParentReceipts G charge) (hnonneg : ∀ v, 0 ≤ charge v)
    (htotal : ∑ v, charge v ≤ 2) :
    ∀ a ∈ parentSet G, ∀ b ∈ parentSet G, ¬ G.Adj a b := by
  classical
  intro a ha b hb hab
  obtain ⟨x,hx,hxa⟩ := (mem_parentSet G a).1 ha
  obtain ⟨z,hz,hzb⟩ := (mem_parentSet G b).1 hb
  by_cases he : x = z
  · subst z
    let L := legsOfTwo G hx hxa
    have hfirst : L.first = a := rfl
    have hsecond : L.second = b := by
      rcases L.exhaustive b hzb with hh | hh
      · exact False.elim (hab.ne (hh.trans hfirst).symm)
      · exact hh.symm
    have hab' : G.Adj L.first L.second := by simpa only [hfirst,hsecond] using hab
    exact adjacent_parent_pair_impossible hc hinter hx L hab' charge hpay hnonneg htotal
  · exact hinter hx hz he hxa hzb hab

theorem physical_donor_window_from_charges (hc : SevenCritical G)
    (hinter : NoInterpairEdges G) (charge : V → ℚ)
    (hpay : ParentReceipts G charge) (hnonneg : ∀ v, 0 ≤ charge v)
    (htotal : ∑ v, charge v ≤ 2)
    (hT : (twoSet G).Nonempty)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    let t := (twoSet G).card
    let nD := (donorSet G).card
    let q := ((donorSet G).filter (fun v => Main7.neighboursIn G (parentSet G) v = 5)).card
    2 ≤ t ∧ t ≤ 5 ∧ 4*t ≤ q + 8 ∧ nD - q ≤ 10 - 2*t ∧
      (t = 5 → nD = 12 ∧ q = 12) :=
  physical_donor_window G hc
    (parentSet_independent_of_charge hc hinter charge hpay hnonneg htotal)
    hT cross kite (donor_card_charge_bound hc charge hpay hnonneg htotal)

end Main7A2
