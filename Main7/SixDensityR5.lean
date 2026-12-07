import Main7.DeliveryBridgeActualD5

open Finset
open scoped BigOperators

namespace Main7.SixDensityR5

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Actual neighbours of the specified degree in the original graph. -/
def neighboursOfDegree (r : ℕ) (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w ↦ G.degree w = r)

omit [DecidableEq V] in
private theorem mem_neighboursOfDegree (r : ℕ) (v w : V) :
    w ∈ neighboursOfDegree G r v ↔ G.Adj v w ∧ G.degree w = r := by
  simp [neighboursOfDegree]

omit [DecidableEq V] in
private theorem neighboursOfDegree_eq_filter (r : ℕ) (v : V) :
    neighboursOfDegree G r v = (degreeVertices G r).filter (G.Adj v) := by
  ext w
  simp [degreeVertices, neighboursOfDegree, and_comm]

/-- These two clauses are the local privacy conclusions needed from the
four-vertex support theorem and the tight 4--4 path theorem. -/
structure FourVertexPrivacy : Prop where
  two_private : ∀ a, G.degree a = 4 → (neighboursOfDegree G 6 a).card = 2 →
    ∀ q ∈ neighboursOfDegree G 6 a, (neighboursOfDegree G 4 q).card = 1
  crowd_private : ∀ a, G.degree a = 4 →
    ∀ q ∈ neighboursOfDegree G 6 a, (neighboursOfDegree G 4 q).card = 3 →
    ∀ p ∈ neighboursOfDegree G 6 a, p ≠ q → (neighboursOfDegree G 4 p).card = 1

private theorem full_neighbour_count (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) {q a : V} (hqa : G.Adj q a)
    (ha : G.degree a = 4) : 3 ≤ (neighboursOfDegree G 6 q).card := by
  have h := hG.vizing_adjacency hcap hqa
  have hsub : ((G.neighborFinset q).filter (fun v ↦ G.degree v = 6 ∧ v ≠ a)) ⊆
      neighboursOfDegree G 6 q := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hc := card_le_card hsub
  omega

private theorem crowd_le_three (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (v : V) :
    (neighboursOfDegree G 4 v).card ≤ 3 := by
  by_contra! h
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (neighboursOfDegree G 4 v).card)
  have hva := (mem_neighboursOfDegree G 4 v a).mp ha
  have hthree := full_neighbour_count G hG hcap hva.1 hva.2
  have hd : Disjoint (neighboursOfDegree G 4 v) (neighboursOfDegree G 6 v) := by
    refine disjoint_left.mpr ?_
    intro b hb hb'
    have hb4 := ((mem_neighboursOfDegree G 4 v b).mp hb).2
    have hb6 := ((mem_neighboursOfDegree G 6 v b).mp hb').2
    omega
  have hsub : neighboursOfDegree G 4 v ∪ neighboursOfDegree G 6 v ⊆ G.neighborFinset v :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hunion := card_le_card hsub
  rw [card_union_of_disjoint hd, G.card_neighborFinset_eq_degree v] at hunion
  have hv := hcap v
  omega

/-- Incoming degree-four payment, measured in sixths of a unit. -/
def receipt (a : V) : ℕ :=
  ∑ q ∈ neighboursOfDegree G 6 a, 6 / (neighboursOfDegree G 4 q).card

private theorem positive_crowd_of_mem {a q : V} (ha : G.degree a = 4)
    (hq : q ∈ neighboursOfDegree G 6 a) : 0 < (neighboursOfDegree G 4 q).card :=
  card_pos.mpr ⟨a, (mem_neighboursOfDegree G 4 q a).mpr
    ⟨((mem_neighboursOfDegree G 6 a q).mp hq).1.symm, ha⟩⟩

private theorem receipt_local (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (hp : FourVertexPrivacy G) {a : V}
    (ha : G.degree a = 4) :
    9 ≤ receipt G a ∧
      (receipt G a = 9 → (neighboursOfDegree G 6 a).card = 3 ∧
        ∀ q ∈ neighboursOfDegree G 6 a, (neighboursOfDegree G 4 q).card = 2) := by
  have hne : ∃ b, G.Adj a b := by
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (G.neighborFinset a).card by
      rw [G.card_neighborFinset_eq_degree, ha]; decide)
    exact ⟨b, (G.mem_neighborFinset a b).mp hb⟩
  let A := neighboursOfDegree G 6 a
  have htwo : 2 ≤ A.card := hG.two_full_neighbours_of_nonisolated hcap hne
  by_cases heq : A.card = 2
  · have hr : receipt G a = A.card * 6 := by
      calc
        _ = ∑ q ∈ A, 6 / (neighboursOfDegree G 4 q).card := rfl
        _ = ∑ _q ∈ A, 6 := sum_congr rfl (fun q hq ↦ by simp [hp.two_private a ha heq q hq])
        _ = _ := by simp
    refine ⟨by omega, ?_⟩
    intro hh
    omega
  have hsize : 3 ≤ A.card := by omega
  by_cases hcrowd : ∃ q ∈ A, (neighboursOfDegree G 4 q).card = 3
  · obtain ⟨q, hq, hq3⟩ := hcrowd
    have hcount := card_erase_add_one hq
    have hqsum : (∑ p ∈ A.erase q, 6 / (neighboursOfDegree G 4 p).card) =
        (A.erase q).card * 6 := by
      calc
        _ = ∑ _p ∈ A.erase q, 6 := by
          apply sum_congr rfl
          intro p hp'
          obtain ⟨hpq, hpA⟩ := mem_erase.mp hp'
          rw [hp.crowd_private a ha q hq hq3 p hpA hpq]
        _ = _ := by simp
    have h := sum_erase_add A (fun p ↦ 6 / (neighboursOfDegree G 4 p).card) hq
    have hr : receipt G a = (A.erase q).card * 6 + 2 := by
      change (∑ p ∈ A, 6 / (neighboursOfDegree G 4 p).card) = _
      rw [← h, hqsum, hq3]
    refine ⟨by omega, ?_⟩
    intro hh
    omega
  have hc2 (p : V) (hpA : p ∈ A) :
      (neighboursOfDegree G 4 p).card = 1 ∨ (neighboursOfDegree G 4 p).card = 2 := by
    have hle := crowd_le_three G hG hcap p
    have hpos := positive_crowd_of_mem G ha hpA
    have hneq : (neighboursOfDegree G 4 p).card ≠ 3 := fun e ↦ hcrowd ⟨p, hpA, e⟩
    omega
  have hpoint (p : V) (hpA : p ∈ A) : 3 ≤ 6 / (neighboursOfDegree G 4 p).card := by
    rcases hc2 p hpA with h | h <;> simp [h]
  have hsum : A.card * 3 ≤ receipt G a := calc
    _ = ∑ _p ∈ A, 3 := by simp
    _ ≤ _ := sum_le_sum hpoint
  refine ⟨by omega, ?_⟩
  intro hr
  have hcard : A.card = 3 := by omega
  have heqsum : (∑ _p ∈ A, (3 : ℕ)) =
      (∑ p ∈ A, 6 / (neighboursOfDegree G 4 p).card) := by
    change _ = receipt G a
    simp [hcard, hr]
  refine ⟨hcard, ?_⟩
  intro p hpA
  have hpay := (sum_eq_sum_iff_of_le hpoint).mp heqsum p hpA
  rcases hc2 p hpA with h | h
  · simp [h] at hpay
  · exact h
private theorem total_receipt_le_active :
    ∑ a ∈ degreeVertices G 4, receipt G a ≤
      ((degreeVertices G 6).filter fun q ↦ (neighboursOfDegree G 4 q).card ≠ 0).card * 6 := by
  classical
  calc
    _ = ∑ a ∈ degreeVertices G 4, ∑ q ∈ degreeVertices G 6,
        if G.Adj a q then 6 / (neighboursOfDegree G 4 q).card else 0 := by
      apply sum_congr rfl
      intro a _
      rw [receipt, neighboursOfDegree_eq_filter, sum_filter]
    _ = ∑ q ∈ degreeVertices G 6, ∑ a ∈ degreeVertices G 4,
        if G.Adj a q then 6 / (neighboursOfDegree G 4 q).card else 0 := sum_comm
    _ ≤ ∑ q ∈ degreeVertices G 6, if (neighboursOfDegree G 4 q).card ≠ 0 then 6 else 0 := by
      apply sum_le_sum
      intro q _
      have hsum : (∑ a ∈ degreeVertices G 4,
          if G.Adj a q then 6 / (neighboursOfDegree G 4 q).card else 0) =
          (neighboursOfDegree G 4 q).card * (6 / (neighboursOfDegree G 4 q).card) := by
        rw [← sum_filter]
        have hfilter : ((degreeVertices G 4).filter fun a ↦ G.Adj a q) =
            neighboursOfDegree G 4 q := by
          rw [neighboursOfDegree_eq_filter]
          ext a
          simp only [mem_filter]
          exact and_congr_right fun _ ↦ G.adj_comm _ _
        rw [hfilter]
        simp
      rw [hsum, Nat.mul_comm]
      by_cases hq : (neighboursOfDegree G 4 q).card = 0
      · simp [hq]
      · simpa [hq] using Nat.div_mul_le_self 6 (neighboursOfDegree G 4 q).card
    _ = _ := by rw [← sum_filter]; simp

private theorem total_receipt_le :
    ∑ a ∈ degreeVertices G 4, receipt G a ≤ (degreeVertices G 6).card * 6 :=
  (total_receipt_le_active G).trans (Nat.mul_le_mul_right 6 (card_le_card (filter_subset _ _)))

private theorem excess_eq_card_diff (hcap : ∀ v, G.degree v ≤ 6)
    (hmin : ∀ v, 4 ≤ G.degree v) :
    inducedExcess G 5 univ =
      ((degreeVertices G 6).card : ℤ) - ((degreeVertices G 4).card : ℤ) := by
  have hterm (v : V) : (G.degree v : ℤ) - 5 =
      (if G.degree v = 6 then (1 : ℤ) else 0) -
      (if G.degree v = 4 then (1 : ℤ) else 0) := by
    have hc := hcap v
    have hm := hmin v
    split <;> split <;> omega
  unfold inducedExcess
  simp only [neighboursIn_univ]
  simp_rw [hterm]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  simp [degreeVertices]

/-- At minimum degree four, the two local privacy conclusions imply the
half-unit surplus bound on actual four-vertices of a six-critical kernel. -/
theorem four_count_le_twice_excess (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (hmin : ∀ v, 4 ≤ G.degree v) (hp : FourVertexPrivacy G) :
    ((degreeVertices G 4).card : ℤ) ≤ 2 * inducedExcess G 5 univ := by
  have hreceive : (degreeVertices G 4).card * 9 ≤ ∑ a ∈ degreeVertices G 4, receipt G a :=
    calc
      _ = ∑ _a ∈ degreeVertices G 4, 9 := by simp
      _ ≤ _ := sum_le_sum fun a ha ↦ (receipt_local G hG hcap hp (mem_filter.mp ha).2).1
  have hscaled := hreceive.trans (total_receipt_le G)
  rw [excess_eq_card_diff G hcap hmin]
  omega

/-- The weak six-density bound at minimum degree four needs no classification. -/
theorem two_le_excess_of_min_four (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (hmin : ∀ v, 4 ≤ G.degree v) (hp : FourVertexPrivacy G) :
    2 ≤ inducedExcess G 5 univ := by
  have hhalf := four_count_le_twice_excess G hG hcap hmin hp
  rw [excess_eq_card_diff G hcap hmin] at *
  by_cases ha : (degreeVertices G 4).Nonempty
  · obtain ⟨a, ha⟩ := ha
    have ha4 : G.degree a = 4 := (mem_filter.mp ha).2
    obtain ⟨q, haq⟩ := card_pos.mp (show 0 < (G.neighborFinset a).card by
      rw [G.card_neighborFinset_eq_degree, ha4]; decide)
    have hqa := ((G.mem_neighborFinset a q).mp haq).symm
    have hsum := hG.adj_degree_sum_ge hqa
    have hq4 : 4 ≤ G.degree q := by omega
    obtain ⟨p, hp'⟩ := card_pos.mp (show 0 < (neighboursOfDegree G 6 a).card from by
      have h := hG.two_full_neighbours_of_nonisolated hcap ⟨q, hqa.symm⟩
      exact lt_of_lt_of_le (by decide : 0 < 2) h)
    have hpa := (mem_neighboursOfDegree G 6 a p).mp hp'
    have hthree := full_neighbour_count G hG hcap hpa.1.symm ha4
    have hpnot : p ∉ neighboursOfDegree G 6 p := by simp [neighboursOfDegree]
    have hsub : insert p (neighboursOfDegree G 6 p) ⊆ degreeVertices G 6 := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨mem_univ _, hpa.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, ((mem_neighboursOfDegree G 6 p v).mp hv).2⟩
    have hfour := card_le_card hsub
    rw [card_insert_of_notMem hpnot] at hfour
    omega
  · have ha0 : (degreeVertices G 4).card = 0 := Nat.eq_zero_of_not_pos (fun h ↦ ha (card_pos.mp h))
    have hthree : 3 ≤ (degreeVertices G 6).card :=
      hG.three_full_candidates hcap _ (fun v hv ↦ mem_filter.mpr ⟨mem_univ v, hv⟩)
    omega

/-- Equality in the half-unit bound forces a cubic support pattern:
each four-vertex sees three six-vertices and their supports are shared by
exactly two four-vertices. -/
theorem full_neighbour_pattern_at_equality (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (hmin : ∀ v, 4 ≤ G.degree v) (hp : FourVertexPrivacy G)
    (heq : ((degreeVertices G 4).card : ℤ) = 2 * inducedExcess G 5 univ)
    {a : V} (ha : G.degree a = 4) :
    (neighboursOfDegree G 6 a).card = 3 ∧
      ∀ q ∈ neighboursOfDegree G 6 a, (neighboursOfDegree G 4 q).card = 2 := by
  have hpoint (p : V) (hpa : p ∈ degreeVertices G 4) : 9 ≤ receipt G p :=
    (receipt_local G hG hcap hp (mem_filter.mp hpa).2).1
  have hcapT := total_receipt_le G
  rw [excess_eq_card_diff G hcap hmin] at heq
  have hcapEq : (degreeVertices G 6).card * 6 = (degreeVertices G 4).card * 9 := by omega
  have hlow : (∑ _p ∈ degreeVertices G 4, (9 : ℕ)) ≤
      (∑ p ∈ degreeVertices G 4, receipt G p) := sum_le_sum hpoint
  have hsum : (∑ _p ∈ degreeVertices G 4, (9 : ℕ)) =
      (∑ p ∈ degreeVertices G 4, receipt G p) := by
    apply le_antisymm hlow
    simpa [hcapEq] using hcapT
  have hpay := (sum_eq_sum_iff_of_le hpoint).mp hsum a (mem_filter.mpr ⟨mem_univ _, ha⟩)
  exact (receipt_local G hG hcap hp ha).2 hpay.symm

/-- At equality every original six-vertex is actually incident with exactly
two original four-vertices. Thus both sides of the real support pattern
are determined, including absence of clean six-vertices. -/
theorem every_full_support_is_shared_at_equality (hG : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6) (hmin : ∀ v, 4 ≤ G.degree v) (hp : FourVertexPrivacy G)
    (heq : ((degreeVertices G 4).card : ℤ) = 2 * inducedExcess G 5 univ)
    {q : V} (hq : G.degree q = 6) :
    (neighboursOfDegree G 4 q).card = 2 := by
  let Q := degreeVertices G 6
  let R := Q.filter (fun p ↦ (neighboursOfDegree G 4 p).card ≠ 0)
  have hsum : (degreeVertices G 4).card * 9 ≤ (∑ p ∈ degreeVertices G 4, receipt G p) := calc
    _ = ∑ _p ∈ degreeVertices G 4, 9 := by simp
    _ ≤ _ := sum_le_sum (fun p hp' ↦ (receipt_local G hG hcap hp (mem_filter.mp hp').2).1)
  have hcapT : (∑ p ∈ degreeVertices G 4, receipt G p) ≤ R.card * 6 :=
    total_receipt_le_active G
  have hcard : Q.card ≤ R.card := by
    have hdiff := excess_eq_card_diff G hcap hmin
    change inducedExcess G 5 univ = (Q.card : ℤ) - ((degreeVertices G 4).card : ℤ) at hdiff
    omega
  have hEq : R = Q := eq_of_subset_of_card_le (filter_subset _ _) hcard
  have hqR : q ∈ R := by rw [hEq]; exact mem_filter.mpr ⟨mem_univ _, hq⟩
  have hqpos : 0 < (neighboursOfDegree G 4 q).card := by
    have hne := (mem_filter.mp hqR).2
    omega
  obtain ⟨a, ha⟩ := card_pos.mp hqpos
  have hqa := (mem_neighboursOfDegree G 4 q a).mp ha
  have haq : q ∈ neighboursOfDegree G 6 a := (mem_neighboursOfDegree G 6 a q).mpr
    ⟨hqa.1.symm, hq⟩
  exact (full_neighbour_pattern_at_equality G hG hcap hmin hp heq hqa.2).2 q haq

#print axioms every_full_support_is_shared_at_equality
#print axioms full_neighbour_pattern_at_equality
#print axioms four_count_le_twice_excess
#print axioms two_le_excess_of_min_four

end Main7.SixDensityR5
