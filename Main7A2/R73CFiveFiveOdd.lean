import Main7A2.R73CFourFiveHigh
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The five-owner odd case is impossible. The refined six-load
bound and the verified saturated-owner theorem replace the original
larger case split. -/
theorem r73c_five_five_odd_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (ha : (degreeClass G 5).card=5)
    (hodd : Odd (Fintype.card V)) : False := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let D := PairedFive G
  let J := edgesBetween G A W
  let I := edgesBetween G W Q
  change A.card=5 at ha
  have hn := r68c_min_five_odd_order_bound hc hS hmin (Nat.not_even_iff_odd.mpr hodd)
  have ho := r57c_min_five_order hc hS hmin
  change Fintype.card V=2*A.card+2+W.card at ho
  obtain ⟨k,hk⟩ := hodd
  have hw : W.card=1 := by omega
  have hQ := r72c_full_class_count hc hS hmin
  change Q.card=A.card+2 at hQ
  have hQc : Q.card=7 := by omega
  have hgood := r68c_nearGoodFiveFive_proved hc
  obtain ⟨hD,heven⟩ := r64c_paired_five_incidence hc hS hmin hgood
  change edgesBetween G A A=(D.card:ℤ) at hD
  obtain ⟨l,hl⟩ := heven
  change D.card=l+l at hl
  have hb := (r63c_paired_charge_budget hc hS hmin hgood).1
  change A.card+D.card+4*(ActualClean G).card≤8 at hb
  have hload := sum_le_sum (s := W) (fun v hv =>
    r63c_six_load_of_small_full hc (by change Q.card≤8; omega) v ((mem_degreeClass G v 6).1 hv))
  simp only [sum_const,nsmul_eq_mul] at hload
  change edgesBetween G W A≤(W.card:ℤ)*2 at hload
  rw [edgesBetween_comm G W A] at hload
  change J≤(W.card:ℤ)*2 at hload
  by_cases hd : D.card=0
  · have hA := r72c_layer_incidence hc hmin 5
    change edgesBetween G A A+J+edgesBetween G A Q=5*(A.card:ℤ) at hA
    have hs : ∃ q ∈ Q, 4≤(lowHits G q).card := by
      by_contra hno
      have hp (q : V) (hq : q ∈ Q) : neighboursIn G A q ≤ 3 := by
        have hh : (lowHits G q).card < 4 := by
          by_contra h
          exact hno ⟨q,hq,by omega⟩
        rw [r60c_lowHits_eq_five_filter hmin] at hh
        change (A.filter (G.Adj q)).card < 4 at hh
        rw [r35c_neighboursIn_card]
        omega
      have hh := sum_le_sum (s := Q) hp
      simp only [sum_const,nsmul_eq_mul] at hh
      change edgesBetween G Q A≤(Q.card:ℤ)*3 at hh
      rw [edgesBetween_comm G Q A] at hh
      omega
    obtain ⟨q,hq,hsat⟩ := hs
    let L := lowHits G q
    have hL : L ⊆ A := by
      intro v hv
      have h := (mem_lowHits G q v).1 hv
      exact (mem_degreeClass G v 5).2 (by have := hmin v; omega)
    have hrem := card_sdiff_add_card_eq_card hL
    change 4≤L.card at hsat
    have hJrow (s : V) (hs : s ∈ W) : neighboursIn G A s≤1 := by
      have hsub : A.filter (G.Adj s) ⊆ A \ L := by
        intro v hv
        obtain ⟨hvA,e⟩ := mem_filter.mp hv
        refine mem_sdiff.mpr ⟨hvA,?_⟩
        intro hvL
        have hv5 := (mem_degreeClass G v 5).1 hvA
        have hq7 := (mem_degreeClass G q 7).1 hq
        have hqF : q ∈ fullNeighbours G v :=
          (mem_fullNeighbours G v q).2 ⟨((mem_lowHits G q v).1 hvL).1.symm,hq7⟩
        have hh := r64_saturated_five_all_full hc hv5 hqF hsat s e.symm
        have hs6 := (mem_degreeClass G s 6).1 hs
        omega
      have h := card_le_card hsub
      rw [r35c_neighboursIn_card]
      omega
    have hJ := sum_le_sum (s := W) hJrow
    simp only [sum_const,nsmul_eq_mul,mul_one] at hJ
    change edgesBetween G W A≤(W.card:ℤ) at hJ
    rw [edgesBetween_comm G W A] at hJ
    change J≤(W.card:ℤ) at hJ
    have hWW : edgesBetween G W W=0 := by
      unfold edgesBetween
      apply sum_eq_zero
      intro s hs
      have h := r77_nin_self_le (G := G) W hs
      have h' := SixSupport.nin_nonneg G W s
      omega
    have hW := r72c_layer_incidence hc hmin 6
    change edgesBetween G W A+edgesBetween G W W+I=6*(W.card:ℤ) at hW
    rw [edgesBetween_comm G W A,hWW] at hW
    change J+0+I=6*(W.card:ℤ) at hW
    have hrow (v : V) (hv : v ∈ Q) : (3:ℤ)≤neighboursIn G Q v := by
      by_cases h : ∃ b, G.Adj v b ∧ G.degree b=5
      · obtain ⟨b,e,hb⟩ := h
        exact r72c_five_contact_full_three hc e hb
      · have hA0 : A.filter (G.Adj v)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro b hb
          exact h ⟨b,(mem_filter.mp hb).2,(mem_degreeClass G b 5).1 (mem_filter.mp hb).1⟩
        have h0 : neighboursIn G A v=0 := by rw [r35c_neighboursIn_card,hA0]; simp
        have hcap := r77_nin_le_card (G := G) W v
        have hp := r57c_min_five_partition hc hmin v
        change neighboursIn G A v+neighboursIn G W v+neighboursIn G Q v=(G.degree v:ℤ) at hp
        have hv7 := (mem_degreeClass G v 7).1 hv
        omega
    have hfull := sum_le_sum (s := Q) hrow
    simp only [sum_const,nsmul_eq_mul] at hfull
    change (Q.card:ℤ)*3≤edgesBetween G Q Q at hfull
    have hqI := r72c_layer_incidence hc hmin 7
    change edgesBetween G Q A+edgesBetween G Q W+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
    rw [edgesBetween_comm G Q A,edgesBetween_comm G Q W] at hqI
    change edgesBetween G A Q+I+edgesBetween G Q Q=7*(Q.card:ℤ) at hqI
    omega
  · have hd2 : D.card=2 := by omega
    obtain ⟨x,hxD⟩ := card_pos.mp (show 0<D.card by omega)
    obtain ⟨hxA,y,e,hy⟩ := mem_filter.mp hxD
    have hx := (mem_degreeClass G x 5).1 hxA
    have hp := r66c_last_owner_one_six hc hS hmin hgood ha hd2
      (by change W.card≤4; omega) e hx hy
    have hJ : J=5 := by
      unfold J edgesBetween
      rw [sum_congr rfl hp]
      simp [A,ha]
    omega

end Main7A2
#print axioms Main7A2.r73c_five_five_odd_impossible
