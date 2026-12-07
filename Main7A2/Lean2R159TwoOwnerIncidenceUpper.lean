import Main7A2.Lean2R159TwoOwnerMarks
open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem nin_nonneg (A : Finset V) (q : V) : 0≤neighboursIn G A q := by
  rw [r35c_neighboursIn_card]
  positivity

theorem min_four_of_no_cubic (hc : SevenCritical G) (hS : defectSum G≤2)
    (hg : (degreeClass G 3).card=0) : ∀ v, 4≤G.degree v := by
  intro v
  have hm := r68_ordinary_min_degree hc hS v
  by_contra hn
  have d : G.degree v=3 := by omega
  have hp := card_pos.mpr ⟨v,(mem_degreeClass G v 3).2 d⟩
  omega

theorem nonfull_low_zero (hc : SevenCritical G) (hS : defectSum G≤2)
    {v : V} (dv : G.degree v<7) : neighboursIn G (Low G) v=0 := by
  rw [r35c_neighboursIn_card]
  have he : (Low G).filter (G.Adj v)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hqL,e⟩ := mem_filter.mp hq
    have hq4 := (mem_filter.mp hqL).2
    have hq3 := r68_ordinary_min_degree hc hS q
    by_cases h : G.degree q=3
    · have := r68_cubic_neighbours_full hc hS h e.symm
      omega
    · have := r51c_quartic_all_full G hc hS (show G.degree q=4 by omega) v e.symm
      omega
  simp [he]

theorem full_owned_or_double (hc : SevenCritical G) (hS : defectSum G≤2)
    (hz : ActualClean G=∅) (hn : PrivateQuarticSupports G=∅)
    (hg : (degreeClass G 3).card=0) {q : V} (hq : q∈degreeClass G 7) :
    q∈PureOwned G ∨ q∈MixedOwned G ∨ q∈DoubleFull G := by
  classical
  let l := neighboursIn G (Low G) q
  let f := neighboursIn G (FiveVertices G) q
  have hl : 0≤l := nin_nonneg _ _
  have hf : 0≤f := nin_nonneg _ _
  have dq := (mem_degreeClass G q 7).1 hq
  by_cases h : l=0
  · have hfpos : 0<f := by
      by_contra hbad
      have hs := lowHits_split (G:=G) q
      change ((lowHits G q).card:ℤ)=f+l at hs
      have hqZ : q∈ActualClean G := mem_filter.mpr ⟨mem_univ _,dq,by omega⟩
      rw [hz] at hqZ
      exact notMem_empty q hqZ
    exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hq,h⟩,hfpos⟩)
  by_cases h2 : 2≤l
  · exact .inr (.inr (mem_filter.mpr ⟨hq,h2⟩))
  have h1 : q∈SingleLowFull G := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hq,
      fun hh => h (mem_filter.mp hh).2⟩,fun hh => h2 (mem_filter.mp hh).2⟩
  rcases single_low_owner hc hS h1 with hC|⟨hM,_⟩|⟨hN,_⟩
  · obtain ⟨_,v,dv,_⟩ := r76_private_cubic_owner hC
    have hp := card_pos.mpr ⟨v,(mem_degreeClass G v 3).2 dv⟩
    omega
  · exact .inr (.inl hM)
  · rw [hn] at hN
    exact False.elim (notMem_empty q hN)

theorem pure_full_row_cap (hc : SevenCritical G) {q : V} (hq : q∈PureOwned G) :
    neighboursIn G (degreeClass G 6) q+neighboursIn G (FiveVertices G) q≤4 := by
  obtain ⟨hqP,hF⟩ := mem_filter.mp hq
  obtain ⟨hq7,hL⟩ := mem_filter.mp hqP
  have dq := (mem_degreeClass G q 7).1 hq7
  rw [r35c_neighboursIn_card] at hF
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((FiveVertices G).filter (G.Adj q)).card by omega)
  have dv := (mem_filter.mp (mem_filter.mp hv).1).2
  have hval := full_count_val G hc (mem_filter.mp hv).2
  have hdeg := four_class_degree hc q
  rw [dq,hL] at hdeg
  omega

theorem mixed_full_row_cap (hc : SevenCritical G) (hS : defectSum G≤2)
    (hg : (degreeClass G 3).card=0) {q : V} (hq : q∈MixedOwned G) :
    neighboursIn G (degreeClass G 6) q+neighboursIn G (FiveVertices G) q≤2 := by
  obtain ⟨h2,hF,hL,_⟩ := r97_mixed_exact hc hS hq
  have dq := (mem_degreeClass G q 7).1 (mem_filter.mp hq).1
  have hL' := hL
  rw [r35c_neighboursIn_card] at hL'
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<((Low G).filter (G.Adj q)).card by omega)
  have dv4 := (mem_filter.mp (mem_filter.mp hv).1).2
  have dvmin := min_four_of_no_cubic hc hS hg v
  have hval := full_count_val G hc (mem_filter.mp hv).2
  have hdeg := four_class_degree hc q
  rw [dq,hF,hL] at hdeg
  omega

theorem double_full_row_cap (hc : SevenCritical G) (hS : defectSum G≤2)
    {q : V} (hq : q∈DoubleFull G) :
    neighboursIn G (degreeClass G 6) q≤1 := by
  obtain ⟨h2,hF,hL,hall⟩ := r97_double_exact hc hS hq
  have dq := (mem_degreeClass G q 7).1 (mem_filter.mp hq).1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(lowHits G q).card by omega)
  have dv := hall v hv
  have hval := full_count_val G hc ((mem_lowHits G q v).1 hv).1
  have hdeg := four_class_degree hc q
  rw [dq,hF,hL] at hdeg
  omega

theorem incidence_upper_param (hc : SevenCritical G) (hS : defectSum G≤2)
    (hz : ActualClean G=∅) (hn : PrivateQuarticSupports G=∅)
    (hg : (degreeClass G 3).card=0) (c : ℤ) (hc0 : 0≤c)
    (hT : ∀ q∈DoubleFull G, neighboursIn G (degreeClass G 6) q≤c) :
    edgesBetween G (degreeClass G 6) (degreeClass G 7)+
      edgesBetween G (FiveVertices G) (degreeClass G 7)≤
      4*((PureOwned G).card:ℤ)+2*((MixedOwned G).card:ℤ)+c*((DoubleFull G).card:ℤ) := by
  classical
  let Q := degreeClass G 7
  let W := degreeClass G 6
  let U := PureOwned G
  let M := MixedOwned G
  let T := DoubleFull G
  have hu : U⊆Q := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1
  have hm : M⊆Q := filter_subset _ _
  have ht : T⊆Q := filter_subset _ _
  have hrow (q : V) (hq : q∈Q) :
      neighboursIn G W q+neighboursIn G (FiveVertices G) q≤
        (if q∈U then (4:ℤ) else 0)+(if q∈M then (2:ℤ) else 0)+(if q∈T then c else 0) := by
    change neighboursIn G (degreeClass G 6) q+neighboursIn G (FiveVertices G) q≤_
    rcases full_owned_or_double hc hS hz hn hg hq with h|h|h
    · have hh := pure_full_row_cap hc h
      change q∈U at h
      rw [if_pos h]
      split_ifs <;> omega
    · have hh := mixed_full_row_cap hc hS hg h
      change q∈M at h
      rw [if_pos h]
      split_ifs <;> omega
    · have hh := hT q h
      have hf := (r97_double_exact hc hS h).2.1
      change q∈T at h
      rw [if_pos h]
      split_ifs <;> omega
  have hsum := sum_le_sum (s:=Q) hrow
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter] at hsum
  have hfilter (A : Finset V) (h : A⊆Q) : Q.filter (fun q => q∈A)=A := by
    ext q
    simp only [mem_filter]
    exact ⟨And.right,fun e => ⟨h e,e⟩⟩
  rw [hfilter U hu,hfilter M hm,hfilter T ht] at hsum
  simp only [sum_const,nsmul_eq_mul] at hsum
  change edgesBetween G Q W+edgesBetween G Q (FiveVertices G)≤_ at hsum
  rw [edgesBetween_comm G Q W,edgesBetween_comm G Q (FiveVertices G)] at hsum
  linarith

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.incidence_upper_param
