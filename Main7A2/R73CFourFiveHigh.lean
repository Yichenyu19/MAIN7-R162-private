import Main7A2.R72CTwoFiveHigh
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r73c_full_noncontact_bound (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (hw : (degreeClass G 6).card ≤ 3)
    (hno : ¬ ∃ q, HighFiveContact G q) :
    ∀ q ∈ degreeClass G 7, 4 ≤ neighboursIn G (degreeClass G 7) q := by
  classical
  intro q hq
  have hq7 := (mem_degreeClass G q 7).1 hq
  by_cases h : ∃ b, G.Adj q b ∧ G.degree b=5
  · obtain ⟨b,e,hb⟩ := h
    have hh := r72c_five_contact_full_three hc e hb
    by_contra hn
    exact hno ⟨q,hq7,by omega,b,e,hb⟩
  · have hA : (degreeClass G 5).filter (G.Adj q)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact h ⟨v,(mem_filter.mp hv).2,(mem_degreeClass G v 5).1 (mem_filter.mp hv).1⟩
    have h0 : neighboursIn G (degreeClass G 5) q=0 := by rw [r35c_neighboursIn_card,hA]; simp
    have hcap := r77_nin_le_card (G := G) (degreeClass G 6) q
    have hp := r57c_min_five_partition hc hmin q
    omega

theorem r73c_small_six_row_cap (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v) (hw : (degreeClass G 6).card ≤ 3) :
    ∀ v ∈ degreeClass G 6, neighboursIn G (degreeClass G 5) v+
      neighboursIn G (degreeClass G 6) v ≤ 3 := by
  classical
  intro v hv
  have hv6 := (mem_degreeClass G v 6).1 hv
  by_cases h : ∃ b, G.Adj v b ∧ G.degree b=5
  · obtain ⟨b,e,hb⟩ := h
    have h3 := r72c_five_contact_full_three hc e hb
    have hp := r57c_min_five_partition hc hmin v
    omega
  · have hA : (degreeClass G 5).filter (G.Adj v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact h ⟨b,(mem_filter.mp hb).2,(mem_degreeClass G b 5).1 (mem_filter.mp hb).1⟩
    have h0 : neighboursIn G (degreeClass G 5) v=0 := by rw [r35c_neighboursIn_card,hA]; simp
    have hcap := r77_nin_self_le (G := G) (degreeClass G 6) hv
    omega

/-- Four paired owners have exact half-unit charge. Hence each has
three full neighbours and one six-neighbour. -/
theorem r73c_four_paired_one_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (ha : (degreeClass G 5).card=4) (hd : (PairedFive G).card=4) :
    ∀ v ∈ degreeClass G 5, neighboursIn G (degreeClass G 6) v=1 := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  change A.card=4 at ha
  change D.card=4 at hd
  have hDA : D ⊆ A := filter_subset _ _
  have he : D=A := eq_of_subset_of_card_le hDA (by rw [ha,hd])
  have hgood := r68c_nearGoodFiveFive_proved hc
  have hpoint (v : V) (hv : v ∈ A) : (1/2:ℚ) ≤ clmzCharge G v := by
    obtain ⟨hvA,u,e,hu⟩ := mem_filter.mp (he.symm ▸ hv)
    exact r63c_adjacent_five_half hc hS hmin hgood e.symm hu ((mem_degreeClass G v 5).1 hvA)
  intro v hv
  change v ∈ A at hv
  have hb := r43c_ordinary_joint_budget G hc hS
  have hFive : FiveVertices G=A := by ext u; simp [FiveVertices,A,degreeClass]
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ u ∈ degreeClass G 4, clmzCharge G u := sum_nonneg (fun u _ => hnon u)
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hh := sum_le_sum (s := A.erase v) (fun u hu => hpoint u (mem_erase.mp hu).2)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,ha] at hh
  norm_num at hh
  have hsplit := sum_erase_add (f := clmzCharge G) (a := v) A hv
  have hcharge : clmzCharge G v=1/2 := by linarith [hpoint v hv]
  obtain ⟨_,u,e,hu⟩ := mem_filter.mp (he.symm ▸ hv)
  have hv5 := (mem_degreeClass G v 5).1 hv
  have hf := (r65c_half_pair_pure hc hS hmin hgood e.symm hu hv5 hcharge).1
  have hQ : neighboursIn G (degreeClass G 7) v=3 := by
    rw [r35c_neighboursIn_card,← r60c_fullNeighbours_eq_filter]
    exact_mod_cast hf
  have hA : A.filter (G.Adj v)={u} := by
    ext w
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hw,ew⟩
      exact r68c_five_induced_matching hc hS hmin ((mem_degreeClass G w 5).1 hw) hv5 hu ew e
    · rintro rfl
      exact ⟨(mem_degreeClass G _ 5).2 hu,e⟩
  have hA1 : neighboursIn G A v=1 := by rw [r35c_neighboursIn_card,hA,card_singleton]; norm_num
  have hp := r57c_min_five_partition hc hmin v
  change neighboursIn G A v+neighboursIn G (degreeClass G 6) v+
    neighboursIn G (degreeClass G 7) v=(G.degree v:ℤ) at hp
  omega

theorem r73c_four_five_high (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=4)
    (hodd : Odd (Fintype.card V)) : ∃ q, HighFiveContact G q := by
  classical
  by_contra hno
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  let K := edgesBetween G W W
  change A.card=4 at ha
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have ho := r57c_min_five_order hc hS hmin
  change Fintype.card V=2*A.card+2+W.card at ho
  obtain ⟨k,hk⟩ := hodd
  have hw : W.card=1 ∨ W.card=3 := by omega
  have hw3 : W.card≤3 := by omega
  have hQ := r72c_full_class_count hc hS hmin
  change Q.card=A.card+2 at hQ
  have hQc : Q.card=6 := by omega
  have hgood := r68c_nearGoodFiveFive_proved hc
  obtain ⟨hD,heven⟩ := r64c_paired_five_incidence hc hS hmin hgood
  change edgesBetween G A A=(D.card:ℤ) at hD
  obtain ⟨l,hl⟩ := heven
  change D.card=l+l at hl
  have hDcap := card_le_card (show D ⊆ A from filter_subset _ _)
  have hfull := sum_le_sum (s := Q) (r73c_full_noncontact_bound hc hmin hw3 hno)
  simp only [sum_const,nsmul_eq_mul] at hfull
  change (Q.card:ℤ)*4 ≤ edgesBetween G Q Q at hfull
  have hqI := r72c_layer_incidence hc hmin 7
  change edgesBetween G Q A+edgesBetween G Q W+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
  rw [edgesBetween_comm G Q A,edgesBetween_comm G Q W] at hqI
  change edgesBetween G A Q+I+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
  have hA := r72c_layer_incidence hc hmin 5
  change edgesBetween G A A+J+edgesBetween G A Q=5*(A.card:ℤ) at hA
  have hW := r72c_layer_incidence hc hmin 6
  change edgesBetween G W A+K+I=6*(W.card:ℤ) at hW
  rw [edgesBetween_comm G W A] at hW
  change J+K+I=6*(W.card:ℤ) at hW
  have hrows := sum_le_sum (s := W) (r73c_small_six_row_cap hc hmin hw3)
  rw [sum_add_distrib] at hrows
  simp only [sum_const,nsmul_eq_mul] at hrows
  change edgesBetween G W A+K≤(W.card:ℤ)*3 at hrows
  rw [edgesBetween_comm G W A] at hrows
  change J+K≤(W.card:ℤ)*3 at hrows
  have hK := r77_edges_nonneg (G := G) W W
  change 0≤K at hK
  have hd2 : 2≤D.card := by omega
  have hj := r64c_refined_five_six_total hc hS hmin hgood (by change 4 ≤ A.card; omega) hd2
  change J≤2*(A.card:ℤ)-(D.card:ℤ) at hj
  have hw1 : W.card=1 := by omega
  have hload := sum_le_sum (s := W) (fun v hv =>
    r63c_six_load_of_small_full hc (by change Q.card≤8; omega) v ((mem_degreeClass G v 6).1 hv))
  simp only [sum_const,nsmul_eq_mul] at hload
  change edgesBetween G W A≤(W.card:ℤ)*2 at hload
  rw [edgesBetween_comm G W A] at hload
  change J≤(W.card:ℤ)*2 at hload
  have hd4 : D.card=4 := by omega
  have hJ : J=4 := by
    unfold J edgesBetween
    rw [sum_congr rfl (r73c_four_paired_one_six hc hS hmin ha hd4)]
    simp [A,ha]
  omega

end Main7A2
#print axioms Main7A2.r73c_full_noncontact_bound
#print axioms Main7A2.r73c_small_six_row_cap
#print axioms Main7A2.r73c_four_paired_one_six
#print axioms Main7A2.r73c_four_five_high
