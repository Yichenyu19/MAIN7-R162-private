import Main7A2.R36CQuadraticOwnerBudget
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A finite collection saturating the sum of its lower bounds
saturates each individual bound. -/
private theorem pointwise_eq_of_sum {S : Finset V} {a b : V → ℤ}
    (hle : ∀ v ∈ S, a v ≤ b v) (hsum : ∑ v ∈ S, b v ≤ ∑ v ∈ S, a v)
    {v : V} (hv : v ∈ S) : b v = a v := by
  have h := single_le_sum (s := S) (f := fun w => b w - a w)
    (fun w hw => sub_nonneg.mpr (hle w hw)) hv
  rw [sum_sub_distrib] at h
  have h' := hle v hv
  omega

/-- In the four-clean branch the 28 physical receiver slots are
exhausted, pointwise: each C has three clean neighbours and each
ordinary cubic support exactly one. -/
theorem r36c_four_clean_support_exact (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 4) :
    (∀ y ∈ clmzC G, neighboursIn G (ActualClean G) y = 3) ∧
    (∀ y ∈ privateCubicSupports G, neighboursIn G (ActualClean G) y = 1) := by
  classical
  obtain ⟨hk,hg,hp⟩ := r36c_four_clean_exact G hc hS hC hz
  have hp0 : ActualFiveReceivers G = ∅ := card_eq_zero.mp hp
  let C := clmzC G
  let L := privateCubicSupports G
  let Z := ActualClean G
  let U := C ∪ L
  let a (y : V) : ℤ := if y ∈ C then 3 else 1
  let b (y : V) := neighboursIn G Z y
  have hdis : Disjoint C L := by
    apply disjoint_left.mpr
    intro v hv hL
    exact (mem_sdiff.mp hL).2 hv
  have hL : L.card + C.card = 3*(degreeClass G 3).card :=
    r35c_private_cubic_slots G hc hS (r34c_B_empty_of_C G hc hS hC)
  have hbound (v : V) (hv : v ∈ U) : a v ≤ b v := by
    rcases mem_union.mp hv with h | h
    · have hrecv := C5_actual_receivers_ge_three hc (r34c_all_C5 hc hS) h
      simpa [a,b,C,Z,h,hp0] using hrecv
    · have hn : v ∉ C := (mem_sdiff.mp h).2
      have hrecv := r35c_private_cubic_receiver G hc h
      simpa [a,b,C,Z,hn,hp0] using hrecv
  have hsumA : (∑ v ∈ U, a v) = 28 := by
    unfold U
    rw [sum_union hdis]
    have h1 : (∑ v ∈ C, a v) = 3*(C.card : ℤ) := by
      rw [show (∑ v ∈ C, a v) = ∑ _v ∈ C, (3:ℤ) from
        sum_congr rfl (fun v hv => if_pos hv)]
      simp [mul_comm]
    have h2 : (∑ v ∈ L, a v) = (L.card : ℤ) := by
      rw [show (∑ v ∈ L, a v) = ∑ _v ∈ L, (1:ℤ) from
        sum_congr rfl (fun v hv => if_neg (mem_sdiff.mp hv).2)]
      simp
    rw [h1,h2]
    change C.card = 8 at hk
    omega
  have hcap : (∑ v ∈ U, b v) ≤ 28 := by
    change edgesBetween G U Z ≤ 28
    rw [edgesBetween_comm G]
    unfold edgesBetween
    have h := sum_le_sum (s := Z) (fun w hw => show neighboursIn G U w ≤ (7:ℤ) from by
      have hw7 := (mem_filter.mp hw).2.1
      have hsub : U.filter (G.Adj w) ⊆ G.neighborFinset w := by
        intro v hv
        exact (G.mem_neighborFinset w v).2 (mem_filter.mp hv).2
      have hcard := card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at hcard
      rw [r35c_neighboursIn_card]
      omega)
    simp only [sum_const,nsmul_eq_mul] at h
    change Z.card = 4 at hz
    rw [hz] at h
    omega
  have heq (v : V) (hv : v ∈ U) : b v = a v :=
    pointwise_eq_of_sum hbound (hsumA.symm ▸ hcap) hv
  constructor
  · intro y hy
    exact (heq y (mem_union_left L hy)).trans (if_pos hy)
  · intro y hy
    exact (heq y (mem_union_right C hy)).trans (if_neg (mem_sdiff.mp hy).2)

/-- Reverse owner multiplicity is exactly two at every cubic in
the four-clean branch. -/
theorem r36c_four_clean_owner_two (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hC : (clmzC G).Nonempty) (hz : (ActualClean G).card = 4) :
    ∀ x, G.degree x = 3 → neighboursIn G (clmzC G) x = 2 := by
  classical
  obtain ⟨hk,hg,hp⟩ := r36c_four_clean_exact G hc hS hC hz
  have hC3 := (r36c_four_clean_support_exact G hc hS hC hz).1
  let X := degreeClass G 3
  let b (x : V) := neighboursIn G (clmzC G) x
  have hle (x : V) (hx : x ∈ X) : b x ≤ 2 := by
    by_contra hn
    have hcard : 0 < ((clmzC G).filter (G.Adj x)).card := by
      have h := r35c_neighboursIn_card G (clmzC G) x
      change b x = _ at h
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hcard
    obtain ⟨hyC,e⟩ := mem_filter.mp hy
    have h := r36c_clean_multiplicity G hc hS ((mem_degreeClass G x 3).1 hx) hyC e
    rw [hC3 y hyC] at h
    change b x + 1 ≤ 3 at h
    omega
  have hs := r36c_C_owner_sum G hc hS
  have hsum : (∑ x ∈ X, (2:ℤ)) ≤ ∑ x ∈ X, b x := by
    simp only [sum_const,nsmul_eq_mul]
    change (X.card : ℤ)*2 ≤ _
    change X.card = 4 at hg
    change (∑ x ∈ X, b x) = ((clmzC G).card : ℤ) at hs
    rw [hg,hs,hk]
    norm_num
  intro x hx
  exact (pointwise_eq_of_sum hle hsum ((mem_degreeClass G x 3).2 hx)).symm

end Main7A2
#print axioms Main7A2.r36c_four_clean_support_exact
#print axioms Main7A2.r36c_four_clean_owner_two
