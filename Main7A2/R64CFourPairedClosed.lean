import Main7A2.R64CAdjacentNumeric
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The four paired owners and five six-vertices residue is impossible.
A cut count on the marked/unmarked six rows replaces pointwise
equality propagation. -/
theorem r64c_four_paired_five_six_impossible (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card = 4) (hd : (PairedFive G).card = 4)
    (hw : (degreeClass G 6).card = 5) (hz : (ActualClean G).card = 0) : False := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  let U := W \ R
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  change A.card = 4 at ha
  change W.card = 5 at hw
  have hAA := (r64c_paired_five_incidence hc hS hmin hgood).1
  change edgesBetween G A A = ((PairedFive G).card:ℤ) at hAA
  have hJ := r64c_five_six_total_bound hc hS hmin hgood
  change J ≤ 3*(A.card:ℤ)-2*((PairedFive G).card:ℤ) at hJ
  have hJr := (r63c_min_five_joint_load hc hS hmin hgood).1
  change J ≤ 2*(R.card:ℤ) at hJr
  have hI := r57c_min_five_joint_incidence hc hS hmin
  change I ≤ J+8-(A.card:ℤ)+((ActualClean G).card:ℤ)+edgesBetween G A A at hI
  have hlo := r57c_six_full_incidence hc hmin
  change 2*(W.card:ℤ)+(R.card:ℤ) ≤ I at hlo
  have hJ4 : J = 4 := by omega
  have hR2 : R.card = 2 := by omega
  have hI12 : I = 12 := by omega
  have hRW : R ⊆ W := filter_subset _ _
  have hU := card_sdiff_add_card_eq_card hRW
  change U.card+R.card=W.card at hU
  have hU3 : U.card = 3 := by omega
  have hUA : edgesBetween G U A = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro v hv
    have he : A.filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
    rw [r35c_neighboursIn_card,he]
    simp
  have hRA := r76_edgesBetween_sdiff_add (G := G) hRW A
  change edgesBetween G U A + edgesBetween G R A = edgesBetween G W A at hRA
  rw [hUA,zero_add,edgesBetween_comm G W A] at hRA
  have hRA4 : edgesBetween G R A = 4 := hRA.trans hJ4
  have hRQ : 3*(R.card:ℤ) ≤ edgesBetween G R Q := by
    have hp (v : V) (hv : v ∈ R) : (3:ℤ) ≤ neighboursIn G Q v := by
      obtain ⟨_,a,ha,e⟩ := mem_filter.mp hv
      have h := full_count_val G hc e
      rw [(mem_degreeClass G a 5).1 ha] at h
      change (3:ℤ) ≤ neighboursIn G (degreeClass G 7) v
      omega
    have h := sum_le_sum (s := R) hp
    simp only [sum_const,nsmul_eq_mul] at h
    simpa [edgesBetween,mul_comm] using h
  have hpartition (B : Finset V) (hB : B ⊆ W) :
      edgesBetween G B A + edgesBetween G B W + edgesBetween G B Q = 6*(B.card:ℤ) := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ _v ∈ B, (6:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have h := r57c_min_five_partition hc hmin v
        rw [(mem_degreeClass G v 6).1 (hB hv)] at h
        exact h
      _ = _ := by simp [mul_comm]
  have hr := hpartition R hRW
  have hRW2 : edgesBetween G R W ≤ 2 := by omega
  have ht := hpartition W (Subset.rfl)
  rw [edgesBetween_comm G W A] at ht
  change J+edgesBetween G W W+I=6*(W.card:ℤ) at ht
  have hWW : edgesBetween G W W = 14 := by omega
  have hUU : edgesBetween G U U ≤ 6 := by
    have hp (v : V) (hv : v ∈ U) : neighboursIn G U v ≤ (2:ℤ) := by
      have h := r77_nin_self_le (G := G) U hv
      omega
    have h := sum_le_sum (s := U) hp
    simp only [sum_const,nsmul_eq_mul,hU3] at h
    norm_num at h
    exact h
  have hsplit := r76_edgesBetween_sdiff_add (G := G) hRW W
  change edgesBetween G U W+edgesBetween G R W=edgesBetween G W W at hsplit
  have hsplit' := r76_edgesBetween_sdiff_add (G := G) hRW U
  change edgesBetween G U U+edgesBetween G R U=edgesBetween G W U at hsplit'
  rw [edgesBetween_comm G W U] at hsplit'
  have hsplit'' := r76_edgesBetween_sdiff_add (G := G) hRW R
  change edgesBetween G U R+edgesBetween G R R=edgesBetween G W R at hsplit''
  rw [edgesBetween_comm G U R,edgesBetween_comm G W R] at hsplit''
  have hnn := r77_edges_nonneg (G := G) R R
  omega

theorem r64c_adjacent_residue_five (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G) {x y : V}
    (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    Fintype.card V ≤ 14 ∨
      ((degreeClass G 5).card = 5 ∧ (PairedFive G).card = 2 ∧
        3 ≤ (degreeClass G 6).card ∧ (degreeClass G 6).card ≤ 4 ∧
        (ActualClean G).card = 0) := by
  rcases r64c_adjacent_numeric_residue hc hS hmin hgood e hx hy with h | ⟨ha,hd,hw,hz⟩ | h
  · exact .inl h
  · exact False.elim (r64c_four_paired_five_six_impossible hc hS hmin hgood ha hd hw hz)
  · exact .inr h

end Main7A2
#print axioms Main7A2.r64c_four_paired_five_six_impossible
#print axioms Main7A2.r64c_adjacent_residue_five
