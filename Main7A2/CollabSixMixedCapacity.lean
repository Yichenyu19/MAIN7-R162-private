import Main7A2.CollabSixTwoCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} [DecidableRel F.Adj]

/-- VAL counts the full neighbours outside any prescribed nonfull neighbour. -/
theorem six_full_row_of_low (hc : SixCritical F) {q a : V}
    (e : F.Adj q a) (ha : F.degree a<6) :
    7-(F.degree a:ℤ) ≤ neighboursIn F (degreeVertices F 6) q := by
  classical
  have h := (sixCritical_edgeMinimal hc).vizing_adjacency hc.degree_le_six e
  have he : (F.neighborFinset q).filter (fun v => F.degree v=6 ∧ v≠a) =
      (degreeVertices F 6).filter (F.Adj q) := by
    ext v
    simp only [mem_filter,SimpleGraph.mem_neighborFinset,degreeVertices,mem_univ,true_and]
    constructor
    · rintro ⟨e,h6,_⟩
      exact ⟨h6,e⟩
    · rintro ⟨h6,e⟩
      exact ⟨e,h6,by intro he; rw [he] at h6; omega⟩
  rw [he] at h
  rw [r35c_neighboursIn_card]
  omega

theorem six_nonfull_full_row (hc : SixCritical F) {a : V}
    (ha3 : 3≤F.degree a) (ha5 : F.degree a≤5) :
    2≤neighboursIn F (degreeVertices F 6 \ twoSupport F) a := by
  classical
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(F.neighborFinset a).card by
    rw [F.card_neighborFinset_eq_degree]; omega)
  have h := (sixCritical_edgeMinimal hc).two_full_neighbours_of_nonisolated hc.degree_le_six
    ⟨w,(F.mem_neighborFinset a w).mp hw⟩
  have he : (F.neighborFinset a).filter (fun v => F.degree v=6) =
      (degreeVertices F 6 \ twoSupport F).filter (F.Adj a) := by
    ext q
    constructor
    · intro hq
      obtain ⟨e,hq6⟩ := mem_filter.mp hq
      have ea := (F.mem_neighborFinset a q).mp e
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq6⟩,?_⟩,ea⟩
      intro hP
      obtain ⟨_,b,hb,eb⟩ := mem_filter.mp hP
      have hne : a≠b := by intro he; rw [he,hb] at ha3; omega
      have := (six_two_private hc hb eb).2 a ea.symm hne
      omega
    · intro hq
      obtain ⟨hq,e⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(F.mem_neighborFinset a q).mpr e,(mem_filter.mp (mem_sdiff.mp hq).1).2⟩
  rw [he] at h
  rw [r35c_neighboursIn_card]
  exact_mod_cast h

/-- Each remaining full vertex has at most three weighted slots:
a cubic consumes three half-slots, a quartic two. -/
theorem six_mixed_row (hc : SixCritical F) (q : V) :
    3*neighboursIn F (degreeVertices F 3) q+
      2*neighboursIn F (degreeVertices F 4) q ≤ 6 := by
  classical
  let A := degreeVertices F 3
  let B := degreeVertices F 4
  let Q := degreeVertices F 6
  have hab : Disjoint A B := by
    apply disjoint_left.mpr
    intro v ha hb
    have h3 := (mem_filter.mp ha).2
    have h4 := (mem_filter.mp hb).2
    omega
  have hq : Disjoint (A∪B) Q := by
    apply disjoint_left.mpr
    intro v hv hq
    have h6 := (mem_filter.mp hq).2
    rcases mem_union.mp hv with h | h <;> have hd := (mem_filter.mp h).2 <;> omega
  have hsum := neighboursIn_sdiff_add F (subset_univ ((A∪B)∪Q)) q
  rw [neighboursIn_univ,neighboursIn_disjoint_union F hq,neighboursIn_disjoint_union F hab] at hsum
  have hn (S : Finset V) : 0≤neighboursIn F S q := by rw [r35c_neighboursIn_card]; positivity
  have hcap := hc.degree_le_six q
  have hnon := hn (univ \ ((A∪B)∪Q))
  change 3*neighboursIn F A q+2*neighboursIn F B q≤6
  by_cases ha : 0<neighboursIn F A q
  · have hpos : 0<(A.filter (F.Adj q)).card := by
      rw [r35c_neighboursIn_card] at ha
      omega
    obtain ⟨a,ha'⟩ := card_pos.mp hpos
    have hd := (mem_filter.mp (mem_filter.mp ha').1).2
    have h := six_full_row_of_low hc (mem_filter.mp ha').2 (by omega)
    change 7-(F.degree a:ℤ)≤neighboursIn F Q q at h
    have hb := hn B
    omega
  · have ha0 := hn A
    by_cases hb : 0<neighboursIn F B q
    · have hpos : 0<(B.filter (F.Adj q)).card := by
        rw [r35c_neighboursIn_card] at hb
        omega
      obtain ⟨b,hb'⟩ := card_pos.mp hpos
      have hd := (mem_filter.mp (mem_filter.mp hb').1).2
      have h := six_full_row_of_low hc (mem_filter.mp hb').2 (by omega)
      change 7-(F.degree b:ℤ)≤neighboursIn F Q q at h
      omega
    · have hb0 := hn B
      omega

/-- Combined capacity after subtracting the private degree-two supports.
This is an actual edge count rather than an abstract allocation premise. -/
theorem six_mixed_capacity (hc : SixCritical F) :
    6*(degreeVertices F 3).card+4*(degreeVertices F 4).card+
      12*(degreeVertices F 2).card ≤ 6*(degreeVertices F 6).card := by
  classical
  let A := degreeVertices F 3
  let B := degreeVertices F 4
  let Q := degreeVertices F 6
  let P := twoSupport F
  let R := Q \ P
  have hA (a : V) (ha : a∈A) : 2≤neighboursIn F R a := by
    have hd := (mem_filter.mp ha).2
    exact six_nonfull_full_row hc (by omega) (by omega)
  have hB (b : V) (hb : b∈B) : 2≤neighboursIn F R b := by
    have hd := (mem_filter.mp hb).2
    exact six_nonfull_full_row hc (by omega) (by omega)
  have hAS := sum_le_sum (s := A) hA
  have hBS := sum_le_sum (s := B) hB
  simp only [sum_const,nsmul_eq_mul] at hAS hBS
  change (A.card:ℤ)*2 ≤ edgesBetween F A R at hAS
  change (B.card:ℤ)*2 ≤ edgesBetween F B R at hBS
  rw [edgesBetween_comm F A R] at hAS
  rw [edgesBetween_comm F B R] at hBS
  have hcap := sum_le_sum (s := R) (fun q _ => six_mixed_row hc q)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hcap
  change 3*edgesBetween F R A+2*edgesBetween F R B≤(R.card:ℤ)*6 at hcap
  have hP : P ⊆ Q := filter_subset _ _
  have hr := card_sdiff_add_card_eq_card hP
  change R.card+P.card=Q.card at hr
  have hp := two_support_card hc
  change P.card=2*(degreeVertices F 2).card at hp
  change 6*A.card+4*B.card+12*(degreeVertices F 2).card≤6*Q.card
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.six_full_row_of_low
#print axioms Main7A2.Collab.six_nonfull_full_row
#print axioms Main7A2.Collab.six_mixed_row
#print axioms Main7A2.Collab.six_mixed_capacity
