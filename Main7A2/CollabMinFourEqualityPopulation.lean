import Main7A2.CollabMinFourEqualityPairs
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_five_full_row (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    {v : V} (hv : G.degree v=5) :
    6≤(degreeClass G 5).card+(FullRow G v).card := by
  let B := degreeClass G 5
  have hvB : v∈B := (mem_degreeClass G v 5).2 hv
  have hsub : G.neighborFinset v ⊆ (B.erase v)∪FullRow G v := by
    intro w hw
    have e := (G.mem_neighborFinset v w).1 hw
    have hwmin := hmin w
    have hwmax := hc.degree_le_six w
    have hw4 : G.degree w≠4 := fun hd =>
      min_four_equality_no_four_five hc hmin heq hd hv e.symm
    by_cases hw5 : G.degree w=5
    · exact mem_union_left _ (mem_erase.mpr ⟨e.ne.symm,(mem_degreeClass G w 5).2 hw5⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,by omega⟩)
  have h := card_le_card hsub
  have hle := card_union_le (B.erase v) (FullRow G v)
  rw [card_erase_of_mem hvB] at hle
  rw [G.card_neighborFinset_eq_degree,hv] at h
  have hpos := card_pos.mpr (show B.Nonempty from ⟨v,hvB⟩)
  change 6≤B.card+(FullRow G v).card
  omega

theorem min_four_equality_four_no_fives (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h4 : (degreeClass G 4).card=4) :
    (degreeClass G 5).card=0 ∧ (degreeClass G 6).card=6 ∧ Fintype.card V=10 := by
  obtain ⟨hev,hex,_,_,hQ⟩ :=
    six_density_four_residue_unconditional hc hmin (by omega)
  change (degreeClass G 6).card=(degreeClass G 4).card+2 at hQ
  have heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ := by
    rw [hex]
    change ((degreeClass G 4).card:ℤ)=2*2
    omega
  have hpop := min_four_equality_five_population hc hmin heq
  have h2 : (degreeClass G 2).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (mem_degreeClass G v 2).1 hv
    have := hmin v
    omega
  have h3 : (degreeClass G 3).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have h := (mem_degreeClass G v 3).1 hv
    have := hmin v
    omega
  have ho := order_layers hc
  obtain ⟨k,hk⟩ := hev
  have h5le : (degreeClass G 5).card≤2 := by omega
  have h5zero : (degreeClass G 5).card=0 := by
    by_contra hn
    have h5two : (degreeClass G 5).card=2 := by omega
    let B := degreeClass G 5
    let Q := degreeClass G 6
    have hlow (v : V) (hv : v∈B) : (4:ℤ)≤neighboursIn G Q v := by
      have hd := (mem_degreeClass G v 5).1 hv
      have h := min_four_equality_five_full_row hc hmin heq hd
      have he : FullRow G v=Q.filter (G.Adj v) := by
        ext w
        simp [FullRow,Q,degreeClass,and_comm]
      rw [he] at h
      rw [r35c_neighboursIn_card]
      omega
    have hsum := sum_le_sum (s:=B) hlow
    simp only [sum_const,nsmul_eq_mul] at hsum
    change (B.card:ℤ)*4≤edgesBetween G B Q at hsum
    have hhi (q : V) (hq : q∈Q) : neighboursIn G B q≤1 := by
      have hd := (mem_degreeClass G q 6).1 hq
      have hs := SixDensityR5.every_full_support_is_shared_at_equality G
        (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq hd
      have he : SixDensityR5.neighboursOfDegree G 4 q=(degreeClass G 4).filter (G.Adj q) := by
        ext a
        simp [SixDensityR5.neighboursOfDegree,degreeClass,and_comm]
      rw [he] at hs
      have hcnt : neighboursIn G (degreeClass G 4) q=2 := by
        rw [r35c_neighboursIn_card,hs]
        norm_num
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<((degreeClass G 4).filter (G.Adj q)).card by omega)
      have ha4 := (mem_degreeClass G a 4).1 (mem_filter.mp ha).1
      have hf := six_full_row_of_low hc (mem_filter.mp ha).2 (by omega)
      have hrow := min_four_row_sum_bound hc q
      change 7-(G.degree a:ℤ)≤neighboursIn G Q q at hf
      change neighboursIn G (degreeClass G 4) q+neighboursIn G B q+neighboursIn G Q q≤6 at hrow
      omega
    have hupper := sum_le_sum (s:=Q) hhi
    simp only [sum_const,nsmul_eq_mul,mul_one] at hupper
    change edgesBetween G Q B≤(Q.card:ℤ) at hupper
    rw [edgesBetween_comm G Q B] at hupper
    change B.card=2 at h5two
    change Q.card=(degreeClass G 4).card+2 at hQ
    omega
  exact ⟨h5zero,by omega,by omega⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_five_full_row
#print axioms Main7A2.Collab.min_four_equality_four_no_fives
