import Main7A2.CollabSixDensityFourUnconditional
open Finset Main7 Main7.SixDensityR5
open scoped BigOperators
namespace Main7A2.Collab.MinFourBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V] in
private theorem mem_neighboursOfDegree (r : ℕ) (v w : V) :
    w ∈ neighboursOfDegree G r v ↔ G.Adj v w ∧ G.degree w = r := by
  simp [neighboursOfDegree]

omit [DecidableEq V] in
private theorem neighboursOfDegree_eq_filter (r : ℕ) (v : V) :
    neighboursOfDegree G r v = (degreeVertices G r).filter (G.Adj v) := by
  ext w
  simp [degreeVertices, neighboursOfDegree, and_comm]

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

private theorem positive_crowd_of_mem {a q : V} (ha : G.degree a = 4)
    (hq : q ∈ neighboursOfDegree G 6 a) : 0 < (neighboursOfDegree G 4 q).card :=
  card_pos.mpr ⟨a, (mem_neighboursOfDegree G 4 q a).mpr
    ⟨((mem_neighboursOfDegree G 6 a q).mp hq).1.symm, ha⟩⟩

theorem receipt_local (hG : EdgeMinimalObstruction G 6)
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
theorem total_receipt_le_active :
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


end Main7A2.Collab.MinFourBudget
#print axioms Main7A2.Collab.MinFourBudget.receipt_local
#print axioms Main7A2.Collab.MinFourBudget.total_receipt_le_active
