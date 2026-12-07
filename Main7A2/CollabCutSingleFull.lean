import Main7A2.CollabCutRows
open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} [DecidableRel H.Adj]

/-- A single omitted full vertex, with at most seven omitted vertices.
Every row adjacent to a matched five has a cut edge because at least
two original full neighbours survive matching deletion. -/
theorem small_cut_single_full {B T : Finset V}
    (hTB : T ⊆ B) (ht : B.card ≤ 7)
    (hT : ∀ v ∈ T, H.degree v = 4)
    (htouch : ∀ v ∈ B, (∃ w ∈ T, H.Adj v w) →
      1 ≤ neighboursIn H (univ \ B) v)
    (hbudget : 1 + edgesBetween H B (univ \ B) ≤ (T.card:ℤ)) : False := by
  classical
  have hz : ∃ v ∈ T, neighboursIn H (univ \ B) v = 0 := by
    by_contra hn
    have hrow (v : V) (hv : v ∈ T) : 1 ≤ neighboursIn H (univ \ B) v := by
      have hnon := cut_row_nonneg (H := H) B v
      have hne : neighboursIn H (univ \ B) v ≠ 0 := fun e => hn ⟨v,hv,e⟩
      omega
    have hs := sum_le_sum (s := T) (fun v hv => hrow v hv)
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    change (T.card:ℤ) ≤ edgesBetween H T (univ \ B) at hs
    have hm := cut_sum_subset (H := H) hTB
    omega
  obtain ⟨v,hv,hzero⟩ := hz
  let N := H.neighborFinset v
  have hNB : N ⊆ B := by
    intro w hw
    by_contra hn
    have hw' : w ∈ (univ \ B).filter (H.Adj v) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,(H.mem_neighborFinset v w).1 hw⟩
    have hp := card_pos.mpr ⟨w,hw'⟩
    rw [r35c_neighboursIn_card] at hzero
    omega
  have hNdiff : N ⊆ B \ T := by
    intro w hw
    refine mem_sdiff.mpr ⟨hNB hw,?_⟩
    intro hwt
    have h := htouch v (hTB hv) ⟨w,hwt,(H.mem_neighborFinset v w).1 hw⟩
    omega
  have hNcard : N.card = 4 := by
    exact hT v hv
  have hsize := card_le_card hNdiff
  rw [card_sdiff_of_subset hTB,hNcard] at hsize
  have hNrow (w : V) (hw : w ∈ N) : 1 ≤ neighboursIn H (univ \ B) w :=
    htouch w (hNB hw) ⟨v,hv,(H.mem_neighborFinset v w).1 hw |>.symm⟩
  have hs := sum_le_sum (s := N) (fun w hw => hNrow w hw)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  change (N.card:ℤ) ≤ edgesBetween H N (univ \ B) at hs
  have hm := cut_sum_subset (H := H) hNB
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.small_cut_single_full
