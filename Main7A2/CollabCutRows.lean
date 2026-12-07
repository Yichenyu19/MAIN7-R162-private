import Main7A2.CollabActualKernelCut
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

theorem cut_row_nonneg (B : Finset V) (v : V) :
    0 ≤ neighboursIn H (univ \ B) v := by
  rw [r35c_neighboursIn_card]
  positivity

theorem cut_sum_subset {B A : Finset V} (h : A ⊆ B) :
    edgesBetween H A (univ \ B) ≤ edgesBetween H B (univ \ B) :=
  sum_le_sum_of_subset_of_nonneg h (fun v _ _ => cut_row_nonneg B v)

theorem cut_row_card_bound {B : Finset V} {v : V} (hv : v ∈ B) :
    (H.degree v:ℤ) + 1 - B.card ≤ neighboursIn H (univ \ B) v := by
  have hs : B.filter (H.Adj v) ⊆ B.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hv] at h
  have he := neighboursIn_sdiff_add H (subset_univ B) v
  rw [neighboursIn_univ,r35c_neighboursIn_card H B v] at he
  have hb : 0 < B.card := card_pos.mpr ⟨v,hv⟩
  omega

theorem cut_row_partition {B T : Finset V} (hTB : T ⊆ B) (v : V) :
    neighboursIn H B v = neighboursIn H T v + neighboursIn H (B \ T) v := by
  have h := neighboursIn_sdiff_add H hTB v
  omega

theorem neighbours_le_card_collab (B : Finset V) (v : V) :
    neighboursIn H B v ≤ (B.card:ℤ) := by
  rw [r35c_neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset (H.Adj v) B)

/-- Many omitted full vertices in a shore of at most six vertices
force distinct extra cut edges at the matched five vertices. -/
theorem small_cut_many_full {B Q T : Finset V}
    (hQB : Q ⊆ B) (hTB : T ⊆ B) (hdis : Disjoint Q T)
    (ht : B.card ≤ 6) (hq : 2 ≤ Q.card)
    (hQ : ∀ v ∈ Q, H.degree v = 6)
    (hT : ∀ v ∈ T, H.degree v = 4)
    (hrow : ∀ v ∈ T, neighboursIn H T v ≤ 1)
    (hbudget : (Q.card:ℤ) + edgesBetween H B (univ \ B) ≤ T.card) : False := by
  classical
  have hqrow (v : V) (hv : v ∈ Q) : 1 ≤ neighboursIn H (univ \ B) v := by
    have h := cut_row_card_bound (H := H) (hQB hv)
    rw [hQ v hv] at h
    omega
  have hqsum := sum_le_sum (s := Q) (fun v hv => hqrow v hv)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hqsum
  change (Q.card:ℤ) ≤ edgesBetween H Q (univ \ B) at hqsum
  have hqcut := cut_sum_subset (H := H) hQB
  have h4 : 4 ≤ T.card := by omega
  have htrow (v : V) (hv : v ∈ T) : 1 ≤ neighboursIn H (univ \ B) v := by
    have hp := cut_row_partition (H := H) hTB v
    have hh := neighbours_le_card_collab (H := H) (B \ T) v
    rw [card_sdiff_of_subset hTB] at hh
    have hle := card_le_card hTB
    have h1 := hrow v hv
    have he := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ,hT v hv] at he
    omega
  have htsum := sum_le_sum (s := T) (fun v hv => htrow v hv)
  simp only [sum_const,nsmul_eq_mul,mul_one] at htsum
  change (T.card:ℤ) ≤ edgesBetween H T (univ \ B) at htsum
  have hunion := cut_sum_subset (H := H) (union_subset hQB hTB)
  change (∑ v ∈ Q ∪ T, neighboursIn H (univ \ B) v) ≤
    edgesBetween H B (univ \ B) at hunion
  rw [sum_union hdis] at hunion
  change edgesBetween H Q (univ \ B) + edgesBetween H T (univ \ B) ≤
    edgesBetween H B (univ \ B) at hunion
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.small_cut_many_full
