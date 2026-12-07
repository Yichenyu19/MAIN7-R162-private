import Main7A2.AuditR82R66SupportStability
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.SixSupport
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Common retained-leg counting proof for both minimum-five
matching branches of R66. Degree-five vertices owe zero; each
degree-four vertex owes one. The row bound and leg lower bound
are on actual edges, not a fractional payment model. -/
theorem capacity_of_rows (r : ℕ) (hr : 0 < r)
    (hdeg : ∀ v, 4 ≤ H.degree v ∧ H.degree v ≤ 6)
    (hleg : ∀ v, H.degree v = 4 → (r:ℤ) ≤ neighboursIn H (Q H) v)
    (hrow : ∀ q ∈ Q H, neighboursIn H (univ.filter (fun v => H.degree v = 4)) q ≤ (r:ℤ)) :
    Capacity H := by
  classical
  intro X hd
  let A := X.filter (fun v => H.degree v = 4)
  let B := support H A
  have hAX : A ⊆ X := filter_subset _ _
  have hB : B ⊆ support H X := by
    intro q hq
    obtain ⟨hqQ,v,hv,e⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hqQ,v,hAX hv,e⟩
  have hAQ : A ⊆ (univ.filter (fun v => H.degree v = 4)) :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have hdebt : (∑ v ∈ X, (5-(H.degree v:ℤ))) = (A.card:ℤ) := by
    calc
      _ = ∑ v ∈ X, (if H.degree v = 4 then (1:ℤ) else 0) := by
        apply sum_congr rfl
        intro v hv
        have h := hdeg v
        have hn : H.degree v ≠ 6 := fun he =>
          disjoint_left.mp hd hv (mem_filter.mpr ⟨mem_univ _,he⟩)
        split_ifs <;> omega
      _ = _ := by rw [← sum_filter]; simp [A]
  have hsame (v : V) (hv : v ∈ A) :
      neighboursIn H (Q H) v = neighboursIn H B v := by
    rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
    have he : (Q H).filter (H.Adj v) = B.filter (H.Adj v) := by
      ext q
      constructor
      · intro hq
        obtain ⟨hqQ,e⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hqQ,v,hv,e.symm⟩,e⟩
      · intro hq
        obtain ⟨hqB,e⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_filter.mp hqB).1,e⟩
    rw [he]
  have hlo : (r:ℤ)*(A.card:ℤ) ≤ edgesBetween H A B := by
    unfold edgesBetween
    calc
      _ = ∑ v ∈ A, (r:ℤ) := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        rw [← hsame v hv]
        exact hleg v (mem_filter.mp hv).2
  have hhi : edgesBetween H B A ≤ (r:ℤ)*(B.card:ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ q ∈ B, (r:ℤ) := by
        apply sum_le_sum
        intro q hq
        exact (nin_mono H hAQ q).trans (hrow q (mem_filter.mp hq).1)
      _ = _ := by simp [mul_comm]
  have hsym := edgesBetween_comm H A B
  have hmul : (r:ℤ)*(A.card:ℤ) ≤ (r:ℤ)*(B.card:ℤ) := by omega
  have hpos : (0:ℤ) < r := by exact_mod_cast hr
  have hab : (A.card:ℤ) ≤ (B.card:ℤ) := le_of_mul_le_mul_left hmul hpos
  have hb := card_le_card hB
  rw [hdebt]
  omega

end Main7A2.SixSupport
#print axioms Main7A2.SixSupport.capacity_of_rows
