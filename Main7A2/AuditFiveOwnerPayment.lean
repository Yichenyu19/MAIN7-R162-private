import Main7A2.AuditFiveAdjustedPayment

open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def FiveVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v = 5)

/-- Each C5 centre has exactly one physical five-owner. -/
theorem C5_unique_five_owner (hc : SevenCritical G) (h5 : AllC5 G)
    {w : V} (hw : w ∈ clmzC G) :
    ((FiveVertices G).filter (G.Adj w)).card = 1 := by
  classical
  obtain ⟨x,s,hx,hs,e,f⟩ := h5 w hw
  have hw7 := ((mem_clmzC G w).1 hw).1
  have hne : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hp := special_lowHits_pair hc e hx hw7 (by omega) hne f
  have he : (FiveVertices G).filter (G.Adj w) = {s} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      obtain ⟨hv5,ewv⟩ := mem_filter.mp hv
      have hdeg := (mem_filter.mp hv5).2
      have hm := (mem_lowHits G w v).2 ⟨ewv,by omega⟩
      rw [hp] at hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with h | h
      · subst v; omega
      · exact h
    · intro h
      subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,f⟩
  rw [he,card_singleton]

theorem private_five_unique_owner {w : V} (hw : w ∈ ActualFiveReceivers G) :
    ((FiveVertices G).filter (G.Adj w)).card = 1 := by
  classical
  obtain ⟨_,_,z,hz,hL⟩ := mem_filter.mp hw
  have he : (FiveVertices G).filter (G.Adj w) = {z} := by
    ext v
    rw [mem_singleton]
    constructor
    · intro hv
      obtain ⟨hv5,ewv⟩ := mem_filter.mp hv
      have hdeg := (mem_filter.mp hv5).2
      have hm := (mem_lowHits G w v).2 ⟨ewv,by omega⟩
      rw [hL,mem_singleton] at hm
      exact hm
    · intro h
      subst v
      have hm : z ∈ lowHits G w := by rw [hL]; simp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,((mem_lowHits G w z).1 hm).1⟩
  rw [he,card_singleton]

/-- Count real owner incidences, not the number of distinct owner
vertices. Several receivers may have the same five-owner. -/
theorem five_owner_incidence_sum (D : Finset V)
    (hD : ∀ w ∈ D, ((FiveVertices G).filter (G.Adj w)).card = 1) :
    (∑ x ∈ FiveVertices G, ((D.filter (G.Adj x)).card : ℚ)) = (D.card : ℚ) := by
  classical
  have hrow (x : V) : ((D.filter (G.Adj x)).card : ℚ) =
      ∑ w ∈ D, if G.Adj x w then (1:ℚ) else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hrow]
  rw [sum_comm]
  have hcol (w : V) (hw : w ∈ D) :
      (∑ x ∈ FiveVertices G, if G.Adj x w then (1:ℚ) else 0) = 1 := by
    have he : (∑ x ∈ FiveVertices G, if G.Adj x w then (1:ℚ) else 0) =
        ∑ x ∈ FiveVertices G, if G.Adj w x then (1:ℚ) else 0 := by
      apply sum_congr rfl
      intro x _
      by_cases h : G.Adj x w
      · simp [h,h.symm]
      · have hn : ¬ G.Adj w x := fun e => h e.symm
        simp [h,hn]
    rw [he,← sum_filter]
    simp [hD w hw]
  rw [sum_congr rfl hcol]
  simp

/-- The exact sum of the local retained charges, including shared
physical owners, yields the R40 five-payment contract. -/
theorem aggregate_five_payment (hc : SevenCritical G) (h5 : AllC5 G)
    (hlocal : ∀ x, G.degree x = 5 →
      (CNeighbours G x).card / (8:ℚ) + (PNeighbours G x).card / (2:ℚ) ≤
        clmzCharge G x) :
    ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ univ.filter (fun v => G.degree v = 5), clmzCharge G v := by
  classical
  have hC := five_owner_incidence_sum (G := G) (clmzC G)
    (fun w hw => C5_unique_five_owner hc h5 hw)
  have hP := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  have h := sum_le_sum (s := FiveVertices G) (fun x hx =>
    hlocal x (mem_filter.mp hx).2)
  rw [sum_add_distrib] at h
  simp_rw [div_eq_mul_inv] at h
  rw [← sum_mul,← sum_mul] at h
  change (∑ x ∈ FiveVertices G, (((clmzC G).filter (G.Adj x)).card : ℚ)) * (8:ℚ)⁻¹ +
    (∑ x ∈ FiveVertices G, (((ActualFiveReceivers G).filter (G.Adj x)).card : ℚ)) * (2:ℚ)⁻¹ ≤
      ∑ x ∈ FiveVertices G, clmzCharge G x at h
  rw [hC,hP] at h
  simpa [FiveVertices,div_eq_mul_inv] using h

/-- A sufficient single remaining structural contract: for a
five-vertex without a quartic neighbour, the count of full neighbours
plus ordinary at-most-two-low full neighbours is at least four. -/
def FiveGoodCapacity (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ x, G.degree x = 5 → (∀ w, G.Adj x w → G.degree w ≠ 4) →
    4 ≤ (fullNeighbours G x).card +
      ((fullNeighbours G x).filter (fun w => (lowHits G w).card ≤ 2 ∧ w ∉ clmzC G)).card

theorem aggregate_five_payment_of_capacity (hc : SevenCritical G) (h5 : AllC5 G)
    (hgood : FiveGoodCapacity G) :
    ((clmzC G).card : ℚ)/8 + ((ActualFiveReceivers G).card : ℚ)/2 ≤
      ∑ v ∈ univ.filter (fun v => G.degree v = 5), clmzCharge G v := by
  classical
  apply aggregate_five_payment hc h5
  intro x hx
  by_cases h4 : ∃ u, G.Adj u x ∧ G.degree u = 4
  · obtain ⟨u,eu,hu⟩ := h4
    exact five_payment_tight_45 hc hu hx eu
  · have hn : ∀ w, G.Adj x w → G.degree w ≠ 4 := by
      intro w e h
      exact h4 ⟨w,e.symm,h⟩
    exact five_payment_of_good_capacity hc hx hn _
      (filter_subset _ _) (fun w hw => (mem_filter.mp hw).2) (hgood x hx hn)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_unique_five_owner
#print axioms Main7A2.AuditSpecial.private_five_unique_owner
#print axioms Main7A2.AuditSpecial.five_owner_incidence_sum
#print axioms Main7A2.AuditSpecial.aggregate_five_payment
#print axioms Main7A2.AuditSpecial.aggregate_five_payment_of_capacity
