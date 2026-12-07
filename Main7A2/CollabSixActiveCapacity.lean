import Main7A2.CollabSixMixedCapacity
import Main7A2.R80CThreeTwoSaturation
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Degree-three and degree-four owners can use neither a two-support
nor a clean full vertex. Count only genuinely available supports. -/
def activeSix (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  degreeVertices G 6 \ (TwoSupports G ∪ CleanSix G)

theorem active_six_card (hc : SixCritical G) :
    (activeSix G).card+2*(degreeClass G 2).card+(CleanSix G).card =
      (degreeClass G 6).card := by
  classical
  have hs : TwoSupports G ∪ CleanSix G ⊆ degreeVertices G 6 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp h
      exact mem_filter.mpr ⟨mem_univ _,two_owner_full hc ha e⟩
    · exact mem_filter.mpr ⟨mem_univ _,(mem_degreeClass G q 6).1 (mem_filter.mp h).1⟩
  have h := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint (two_support_clean_disjoint hc),SixDensityLocal.two_support_card hc] at h
  change (activeSix G).card+(2*(degreeClass G 2).card+(CleanSix G).card)=(degreeClass G 6).card at h
  omega

theorem active_full_neighbour (hc : SixCritical G) {a q : V}
    (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4)
    (hq : G.degree q=6) (e : G.Adj a q) : q∈activeSix G := by
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,?_⟩
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨b,hb,eb⟩ := two_support_mem.mp h
    have he := two_owner_private hc hb eb.symm e.symm (by omega)
    rw [he,hb] at ha3
    omega
  · have hh := (mem_filter.mp h).2 a e.symm
    omega

theorem active_full_row (hc : SixCritical G) {a : V}
    (ha3 : 3≤G.degree a) (ha4 : G.degree a≤4) :
    2≤neighboursIn G (activeSix G) a := by
  classical
  have h := full_neighbours_two hc a
  have he : (G.neighborFinset a).filter (fun q => G.degree q=6) =
      (activeSix G).filter (G.Adj a) := by
    ext q
    constructor
    · intro hq
      obtain ⟨eq,hq6⟩ := mem_filter.mp hq
      have e := (G.mem_neighborFinset a q).mp eq
      exact mem_filter.mpr ⟨active_full_neighbour hc ha3 ha4 hq6 e,e⟩
    · intro hq
      obtain ⟨hq,e⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨(G.mem_neighborFinset a q).mpr e,(mem_filter.mp (mem_sdiff.mp hq).1).2⟩
  rw [he] at h
  rw [r35c_neighboursIn_card]
  exact_mod_cast h

/-- Charge only the active support class, not clean vertices.
This strengthens the mixed capacity bound by the entire clean population. -/
theorem active_mixed_capacity (hc : SixCritical G) :
    6*(degreeVertices G 3).card+4*(degreeVertices G 4).card≤6*(activeSix G).card := by
  classical
  let A := degreeVertices G 3
  let B := degreeVertices G 4
  let R := activeSix G
  have hA (a : V) (ha : a∈A) : 2≤neighboursIn G R a := by
    have hd := (mem_filter.mp ha).2
    exact active_full_row hc (by omega) (by omega)
  have hB (b : V) (hb : b∈B) : 2≤neighboursIn G R b := by
    have hd := (mem_filter.mp hb).2
    exact active_full_row hc (by omega) (by omega)
  have hAS := sum_le_sum (s := A) hA
  have hBS := sum_le_sum (s := B) hB
  simp only [sum_const,nsmul_eq_mul] at hAS hBS
  change (A.card:ℤ)*2≤edgesBetween G A R at hAS
  change (B.card:ℤ)*2≤edgesBetween G B R at hBS
  rw [edgesBetween_comm G A R] at hAS
  rw [edgesBetween_comm G B R] at hBS
  have hcap := sum_le_sum (s := R) (fun q _ => six_mixed_row hc q)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hcap
  change 3*edgesBetween G R A+2*edgesBetween G R B≤(R.card:ℤ)*6 at hcap
  change 6*A.card+4*B.card≤6*R.card
  omega

/-- With two degree-two vertices and at most ten full vertices,
all other low vertices compete for at most two active supports. -/
theorem two_owners_active_bound (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2)
    (hQ : (degreeClass G 6).card≤10) :
    (activeSix G).card≤2 ∧
      3*(degreeVertices G 3).card+2*(degreeVertices G 4).card≤6 := by
  have h := active_six_card hc
  have hC := two_clean_four hc (by omega)
  have hm := active_mixed_capacity hc
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.active_six_card
#print axioms Main7A2.Collab.active_full_neighbour
#print axioms Main7A2.Collab.active_full_row
#print axioms Main7A2.Collab.active_mixed_capacity
#print axioms Main7A2.Collab.two_owners_active_bound
