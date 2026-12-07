import Main7A2.CollabSmallKernelCut
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

theorem collab_neighbours_mono {A B : Finset V} (hab : A ⊆ B) (v : V) :
    neighboursIn H A v ≤ neighboursIn H B v := by
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
  exact_mod_cast card_le_card (show A.filter (H.Adj v) ⊆ B.filter (H.Adj v) from
    fun w hw => mem_filter.mpr ⟨hab (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩)

/-- The no-omitted-full case of A2 d5_small_order. This abstract
cut lemma requires only the actual retained degree and row bounds.
If the omitted shore has no full vertices, every row contributes
a cut edge. The budget forces all omitted vertices into T, where
the induced matching condition improves the row bound to three. -/
theorem no_full_omitted_shore {B Q T : Finset V}
    (hdis : Disjoint B Q)
    (hbudget : edgesBetween H B (univ \ B) ≤ ((B.filter (· ∈ T)).card:ℤ))
    (hQ : ∀ v ∈ B, 1 ≤ neighboursIn H Q v)
    (hTdegree : ∀ v ∈ T, H.degree v = 4)
    (hTrow : ∀ v ∈ T, neighboursIn H T v ≤ 1) :
    B = ∅ := by
  classical
  have hsub : Q ⊆ univ \ B := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hb => disjoint_left.mp hdis hb hv⟩
  have hrow (v : V) (hv : v ∈ B) : 1 ≤ neighboursIn H (univ \ B) v :=
    (hQ v hv).trans (collab_neighbours_mono hsub v)
  have hs := sum_le_sum (s := B) (fun v hv => hrow v hv)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  change (B.card:ℤ) ≤ edgesBetween H B (univ \ B) at hs
  have hBt : B.filter (· ∈ T) = B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hBT : B ⊆ T := by
    intro v hv
    exact (mem_filter.mp (show v ∈ B.filter (· ∈ T) by rw [hBt]; exact hv)).2
  have hrow3 (v : V) (hv : v ∈ B) : 3 ≤ neighboursIn H (univ \ B) v := by
    have hin := (collab_neighbours_mono hBT v).trans (hTrow v (hBT hv))
    have he := neighboursIn_sdiff_add H (subset_univ B) v
    rw [neighboursIn_univ,hTdegree v (hBT hv)] at he
    omega
  have hs3 := sum_le_sum (s := B) (fun v hv => hrow3 v hv)
  simp only [sum_const,nsmul_eq_mul] at hs3
  change (B.card:ℤ)*3 ≤ edgesBetween H B (univ \ B) at hs3
  rw [hBt] at hbudget
  exact card_eq_zero.mp (by omega)

end Main7A2.Collab
#print axioms Main7A2.Collab.no_full_omitted_shore
