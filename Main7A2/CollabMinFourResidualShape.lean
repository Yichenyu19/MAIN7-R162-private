import Main7A2.CrossGroupDensityGateway
import Main7.InducedPhysicalSlots
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem residual_class_disjoint (i j : ℕ) (h : i≠j) :
    Disjoint (degreeClass G i) (degreeClass G j) := by
  apply disjoint_left.mpr
  intro v hi hj
  exact h (((mem_degreeClass G v i).1 hi).symm.trans ((mem_degreeClass G v j).1 hj))

theorem residual_class_cover (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v) :
    degreeClass G 4 ∪ degreeClass G 5 ∪ degreeClass G 6 = univ := by
  apply eq_univ_of_forall
  intro v
  have h := hmin v
  have hh := hc.degree_le_six v
  have hv : G.degree v=4 ∨ G.degree v=5 ∨ G.degree v=6 := by omega
  rcases hv with h|h|h
  · exact mem_union_left _ (mem_union_left _ ((mem_degreeClass G v 4).2 h))
  · exact mem_union_left _ (mem_union_right _ ((mem_degreeClass G v 5).2 h))
  · exact mem_union_right _ ((mem_degreeClass G v 6).2 h)

theorem residual_row_exact (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v) (v : V) :
    neighboursIn G (degreeClass G 4) v+neighboursIn G (degreeClass G 5) v+
      neighboursIn G (degreeClass G 6) v=(G.degree v:ℤ) := by
  have hab := residual_class_disjoint (G:=G) 4 5 (by decide)
  have hq : Disjoint (degreeClass G 4 ∪ degreeClass G 5) (degreeClass G 6) :=
    disjoint_union_left.mpr ⟨residual_class_disjoint 4 6 (by decide),
      residual_class_disjoint 5 6 (by decide)⟩
  rw [←neighboursIn_disjoint_union G hab,←neighboursIn_disjoint_union G hq,
    residual_class_cover hc hmin,neighboursIn_univ]

theorem residual_row_card {S : Finset V} (v : V) :
    neighboursIn G S v≤(S.card:ℤ) := by
  rw [r35c_neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset (G.Adj v) S)

theorem residual_row_self_card {S : Finset V} {v : V} (hv : v∈S) :
    neighboursIn G S v+1≤(S.card:ℤ) := by
  have hs : S.filter (G.Adj v)⊆S.erase v := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2.ne.symm,(mem_filter.mp hw).1⟩
  have h := card_le_card hs
  rw [card_erase_of_mem hv] at h
  have hp := card_pos.mpr ⟨v,hv⟩
  rw [r35c_neighboursIn_card]
  omega

theorem residual_fullRow_card (v : V) :
    neighboursIn G (degreeClass G 6) v=((FullRow G v).card:ℤ) := by
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 6).filter (G.Adj v)=FullRow G v := by
    ext w
    simp [FullRow,degreeClass,degreeVertices,and_comm]
  rw [he]

/-- With only two quintics a quintic must have three full neighbours:
otherwise VAL forbids all quartic neighbours, and its own layer has at
most one other vertex. -/
theorem residual_five_full_three (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h5 : (degreeClass G 5).card=2) {v : V} (hv : G.degree v=5) :
    3≤neighboursIn G (degreeClass G 6) v := by
  have hrow := residual_row_exact hc hmin v
  have hself := residual_row_self_card (G:=G) ((mem_degreeClass G v 5).2 hv)
  by_contra hn
  have hz : neighboursIn G (degreeClass G 4) v=0 := by
    rw [r35c_neighboursIn_card]
    suffices h : (degreeClass G 4).filter (G.Adj v)=∅ by simp [h]
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hd := (mem_degreeClass G a 4).1 (mem_filter.mp ha).1
    have h := six_full_row_of_low hc (mem_filter.mp ha).2 (by omega)
    change 7-(G.degree a:ℤ)≤neighboursIn G (degreeClass G 6) v at h
    omega
  omega

theorem residual_five_incidence (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h5 : (degreeClass G 5).card=2) :
    6≤edgesBetween G (degreeClass G 5) (degreeClass G 6) := by
  have h := sum_le_sum (s:=degreeClass G 5) (fun v hv =>
    residual_five_full_three hc hmin h5 ((mem_degreeClass G v 5).1 hv))
  simp only [sum_const,nsmul_eq_mul] at h
  change ((degreeClass G 5).card:ℤ)*3≤edgesBetween G (degreeClass G 5) (degreeClass G 6) at h
  omega

/-- The cut of the full-degree layer is even, since all its vertices
have even degree and internal edges are counted twice. -/
theorem residual_full_cut_even (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v) :
    ∃ k : ℤ, edgesBetween G (degreeClass G 4) (degreeClass G 6)+
      edgesBetween G (degreeClass G 5) (degreeClass G 6)=2*k := by
  let Q := degreeClass G 6
  have hr (q : V) (hq : q∈Q) := residual_row_exact hc hmin q
  have hs : (∑ q∈Q, (neighboursIn G (degreeClass G 4) q+
      neighboursIn G (degreeClass G 5) q+neighboursIn G Q q))=∑ _q∈Q,(6:ℤ) := by
    apply sum_congr rfl
    intro q hq
    rw [hr q hq,(mem_degreeClass G q 6).1 hq]
    rfl
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  rw [sum_neighboursIn_eq_two_induced_edges] at hs
  change edgesBetween G Q (degreeClass G 4)+edgesBetween G Q (degreeClass G 5)+
    2*((G.induce (↑Q : Set V)).edgeFinset.card:ℤ)=(Q.card:ℤ)*6 at hs
  rw [edgesBetween_comm G Q (degreeClass G 4),edgesBetween_comm G Q (degreeClass G 5)] at hs
  change edgesBetween G (degreeClass G 4) (degreeClass G 6)+
    edgesBetween G (degreeClass G 5) (degreeClass G 6)+
    2*((G.induce (↑Q : Set V)).edgeFinset.card:ℤ)=(Q.card:ℤ)*6 at hs
  refine ⟨(edgesBetween G (degreeClass G 4) (degreeClass G 6)+
    edgesBetween G (degreeClass G 5) (degreeClass G 6))/2,?_⟩
  omega

/-- Exact ten-vertex residual shape at the population level. -/
theorem residual_ten_incidence_shape (hc : SixCritical G) (hmin : ∀ v, 4≤G.degree v)
    (h4 : (degreeClass G 4).card=3) (h5 : (degreeClass G 5).card=2)
    (h6 : (degreeClass G 6).card=5) :
    (CleanSix G).card=0 ∧
    ((degreeClass G 4).filter (fun a => (FullRow G a).card=2)).card=1 ∧
    edgesBetween G (degreeClass G 4) (degreeClass G 6)=8 ∧
    edgesBetween G (degreeClass G 5) (degreeClass G 6)=6 := by
  have hbud := min_four_two_row_clean_budget hc
  have hcap := min_four_joint_capacity hc hmin
  have hA := min_four_quartic_incidence hc
  have hB := residual_five_incidence hc hmin h5
  obtain ⟨k,hk⟩ := residual_full_cut_even hc hmin
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.residual_ten_incidence_shape
