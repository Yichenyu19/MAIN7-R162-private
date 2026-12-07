import Main7A2.BetaDonorPhysical
import Main7A2.AuditRemoteLowLink
open Main7 Finset
open scoped BigOperators
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable def clmzB : Finset V := by
  classical
  exact univ.filter (fun v => G.degree v = 6 ∧ ∃ x, G.Adj v x ∧ G.degree x = 3)

noncomputable def clmzC : Finset V := by
  classical
  exact univ.filter (fun v => G.degree v = 7 ∧ ∃ x z, x ≠ z ∧
    G.Adj v x ∧ G.degree x = 3 ∧ G.Adj v z ∧ G.degree z ≤ 5)

noncomputable def lowHits (v : V) : Finset V := by
  classical
  exact (G.neighborFinset v).filter (fun w => G.degree w ≤ 5)

noncomputable def specialHits (v : V) : ℕ :=
  (allParentHits G v).card + ((clmzB G).filter (G.Adj v)).card +
    ((clmzC G).filter (G.Adj v)).card

/-- CLMZ Section 3, directed transfers R1--R5. A is parentSet
(which equals their A in a SevenCritical graph). No normalization
of the degree-2 or degree-3 special payments is made. -/
noncomputable def clmzSend (v w : V) : ℚ := by
  classical
  exact if G.Adj v w then
    (if G.degree v = 7 then
      if (lowHits G v).card = 0 then
        if w ∈ parentSet G ∨ w ∈ clmzB G ∨ w ∈ clmzC G then
          1 / (specialHits G v : ℚ) else 0
      else if G.degree w = 2 then 2
      else if G.degree w = 3 then 1
      else if G.degree w = 4 ∨ G.degree w = 5 then
        1 / ((lowHits G v).card : ℚ) else 0
    else 0) +
    (if G.degree v = 6 ∧ G.degree w = 3 then 1 else 0) +
    (if G.degree v = 5 ∧ w ∈ clmzC G then 1/8 else 0) +
    (if G.degree v = 5 ∧ G.degree w = 4 then 1/2 else 0)
    else 0

noncomputable def clmzCharge (v : V) : ℚ :=
  (G.degree v : ℚ) - 6 - ∑ w, clmzSend G v w + ∑ w, clmzSend G w v

theorem mem_clmzB (v : V) :
    v ∈ clmzB G ↔ G.degree v = 6 ∧ ∃ x, G.Adj v x ∧ G.degree x = 3 := by
  classical
  simp [clmzB]

theorem mem_clmzC (v : V) :
    v ∈ clmzC G ↔ G.degree v = 7 ∧ ∃ x z, x ≠ z ∧
      G.Adj v x ∧ G.degree x = 3 ∧ G.Adj v z ∧ G.degree z ≤ 5 := by
  classical
  simp [clmzC]

theorem mem_lowHits (v w : V) :
    w ∈ lowHits G v ↔ G.Adj v w ∧ G.degree w ≤ 5 := by
  classical
  simp [lowHits]

theorem clmzSend_nonneg (v w : V) : 0 ≤ clmzSend G v w := by
  classical
  unfold clmzSend
  split_ifs <;> positivity

theorem clmzCharge_total :
    (∑ v, clmzCharge G v) =
      2 * (G.edgeFinset.card : ℚ) - 6 * (Fintype.card V : ℚ) := by
  classical
  unfold clmzCharge
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
  have hsum : (∑ v : V, (G.degree v : ℚ)) =
      2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hsum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Finset.sum_comm (s := (univ : Finset V)) (t := univ)
      (f := fun v w => clmzSend G w v)]
  ring

theorem parent_lowHits_singleton (hc : SevenCritical G) {x a : V}
    (hx : G.degree x = 2) (ha : G.Adj x a) :
    lowHits G a = {x} := by
  classical
  have h7 := degree_two_parent_full hc hx ha.symm
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour ha
  ext w
  rw [mem_lowHits,Finset.mem_singleton]
  constructor
  · rintro ⟨e,hle⟩
    by_contra hn
    have h := tight_root_neighbour_degree_eq hc.no_seven_colour hx h7 ha e (Ne.symm hn) φ
    omega
  · rintro rfl
    exact ⟨ha.symm,by omega⟩

theorem parent_send_exact (hc : SevenCritical G) {x a : V}
    (hx : G.degree x = 2) (ha : G.Adj x a) (w : V) :
    clmzSend G a w = if w = x then 2 else 0 := by
  classical
  have h7 := degree_two_parent_full hc hx ha.symm
  have hs := parent_lowHits_singleton G hc hx ha
  by_cases he : w = x
  · subst w
    simp [clmzSend,ha.symm,h7,hx,hs]
  · by_cases e : G.Adj a w
    · have hnot : w ∉ lowHits G a := by simp [hs,he]
      have hgt : 5 < G.degree w := by
        by_contra hn
        exact hnot ((mem_lowHits G a w).2 ⟨e,by omega⟩)
      have h2 : G.degree w ≠ 2 := by omega
      have h3 : G.degree w ≠ 3 := by omega
      have h4 : G.degree w ≠ 4 := by omega
      have h5 : G.degree w ≠ 5 := by omega
      simp [clmzSend,e,h7,hs,he,h2,h3,h4,h5]
    · simp [clmzSend,e,he]

theorem parent_total_send (hc : SevenCritical G) {a : V} (ha : a ∈ parentSet G) :
    ∑ w, clmzSend G a w = 2 := by
  classical
  obtain ⟨x,hx,hxa⟩ := (mem_parentSet G a).1 ha
  simp_rw [parent_send_exact G hc hx hxa]
  simp

/-- Remaining part of CLMZ Proposition 3.2: a clean donor of
type A meets neither B nor C. Kept explicitly until proved. -/
def DonorSpecialSeparation : Prop :=
  ∀ d ∈ donorSet G, ∀ w, G.Adj d w → w ∉ clmzB G ∧ w ∉ clmzC G

theorem donor_send_to_parent (hc : SevenCritical G)
    (sep : DonorSpecialSeparation G)
    {d a : V} (hd : d ∈ donorSet G) (ha : a ∈ parentSet G)
    (e : G.Adj d a) :
    clmzSend G d a = 1 / ((allParentHits G d).card : ℚ) := by
  classical
  obtain ⟨h7,hlow⟩ := donor_degree_seven_and_no_low_neighbour hc hd
  have hL : lowHits G d = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨had,hle⟩ := (mem_lowHits G d w).1 hw
    have := hlow w had
    omega
  have hB : (clmzB G).filter (G.Adj d) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw,h⟩ := Finset.mem_filter.mp hw
    exact (sep d hd w h).1 hw
  have hC : (clmzC G).filter (G.Adj d) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hw,h⟩ := Finset.mem_filter.mp hw
    exact (sep d hd w h).2 hw
  simp [clmzSend,e,h7,hL,ha,specialHits,hB,hC]

theorem clmz_parent_receipts (hc : SevenCritical G)
    (sep : DonorSpecialSeparation G) : ParentReceipts G (clmzCharge G) := by
  classical
  intro a ha
  have hsum : (∑ d ∈ (donorSet G).filter (G.Adj a),
      1 / ((allParentHits G d).card : ℚ)) ≤ ∑ d, clmzSend G d a := by
    calc
      _ = ∑ d ∈ (donorSet G).filter (G.Adj a), clmzSend G d a := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨hd,e⟩ := Finset.mem_filter.mp hd
        exact (donor_send_to_parent G hc sep hd ha e.symm).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun d _ _ => clmzSend_nonneg G d a)
  unfold clmzCharge
  rw [parent_degree G hc ha,parent_total_send G hc ha]
  norm_num at hsum ⊢
  linarith

theorem no_degree_two_of_clmz (hc : SevenCritical G)
    (sep : DonorSpecialSeparation G)
    (hnonneg : ∀ v, 0 ≤ clmzCharge G v)
    (hexcess : 2 * (G.edgeFinset.card : ℤ) - 6 * (Fintype.card V : ℤ) ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    ∀ x, G.degree x ≠ 2 := by
  apply no_degree_two_of_remaining_contracts hc (clmzCharge G)
    (clmz_parent_receipts G hc sep) hnonneg _ cross kite
  rw [clmzCharge_total]
  exact_mod_cast hexcess

end Main7A2
