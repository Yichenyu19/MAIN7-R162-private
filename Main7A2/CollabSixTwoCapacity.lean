import Main7A2.CollabSixDensityLow
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.Collab
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : SimpleGraph V} [DecidableRel F.Adj]

/-- Actual six-vertices supporting a two-vertex. -/
def twoSupport (F : SimpleGraph V) [DecidableRel F.Adj] : Finset V :=
  (degreeVertices F 6).filter (fun q => ∃ a, F.degree a=2 ∧ F.Adj q a)

theorem two_support_card (hc : SixCritical F) :
    (twoSupport F).card=2*(degreeVertices F 2).card := by
  classical
  let A := degreeVertices F 2
  let Q := degreeVertices F 6
  let P := twoSupport F
  have hA (a : V) (ha : a ∈ A) : neighboursIn F P a=2 := by
    have ha2 := (mem_filter.mp ha).2
    have he : P.filter (F.Adj a) = F.neighborFinset a := by
      ext q
      constructor
      · intro h
        exact (F.mem_neighborFinset a q).mpr (mem_filter.mp h).2
      · intro h
        have e := (F.mem_neighborFinset a q).mp h
        have hq := (six_two_private hc ha2 e.symm).1
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,
          a,ha2,e.symm⟩,e⟩
    rw [r35c_neighboursIn_card,he,F.card_neighborFinset_eq_degree,ha2]
    norm_num
  have hP (q : V) (hq : q ∈ P) : neighboursIn F A q=1 := by
    obtain ⟨_,a,ha,e⟩ := mem_filter.mp hq
    have hp := (six_two_private hc ha e).2
    have he : A.filter (F.Adj q)={a} := by
      ext w
      constructor
      · intro h
        have hw2 := (mem_filter.mp (mem_filter.mp h).1).2
        have ew := (mem_filter.mp h).2
        apply mem_singleton.mpr
        by_contra hn
        have := hp w ew hn
        omega
      · intro h
        rw [mem_singleton] at h
        subst w
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,e⟩
    rw [r35c_neighboursIn_card,he,card_singleton]
    norm_num
  have hAP : edgesBetween F A P=2*(A.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hA]
    simp [mul_comm]
  have hPA : edgesBetween F P A=(P.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hP]
    simp
  rw [edgesBetween_comm F A P,hPA] at hAP
  exact_mod_cast hAP

/-- If a vertex of degree three, four, or five exists, both of
its VAL full neighbours lie outside the private two-support class. -/
theorem two_support_capacity (hc : SixCritical F) {v : V}
    (hv3 : 3≤F.degree v) (hv5 : F.degree v≤5) :
    2*(degreeVertices F 2).card+2 ≤ (degreeVertices F 6).card := by
  classical
  let P := twoSupport F
  let Q := degreeVertices F 6
  let T := (F.neighborFinset v).filter (fun q => F.degree q=6)
  have hP : P ⊆ Q := filter_subset _ _
  have hT : T ⊆ Q \ P := by
    intro q hq
    obtain ⟨eq,hq6⟩ := mem_filter.mp hq
    have e := (F.mem_neighborFinset v q).mp eq
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq6⟩,?_⟩
    intro hqP
    obtain ⟨_,a,ha,ea⟩ := mem_filter.mp hqP
    have hne : v≠a := by intro h; rw [h,ha] at hv3; omega
    have h := (six_two_private hc ha ea).2 v e.symm hne
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0<(F.neighborFinset v).card by
    rw [F.card_neighborFinset_eq_degree]; omega)
  have ht : 2≤T.card :=
    (sixCritical_edgeMinimal hc).two_full_neighbours_of_nonisolated hc.degree_le_six
      ⟨w,(F.mem_neighborFinset v w).mp hw⟩
  have hh := card_le_card hT
  rw [card_sdiff_of_subset hP] at hh
  have hp := two_support_card hc
  change P.card=2*(degreeVertices F 2).card at hp
  change 2*(degreeVertices F 2).card+2≤Q.card
  omega

/-- In the bounded density interface the number of degree-two
vertices is at most five, or at most four if another nonfull
degree occurs. -/
theorem two_support_bounded (hc : SixCritical F)
    (hq : (degreeVertices F 6).card≤10) :
    (degreeVertices F 2).card≤5 ∧
      ((∃ v, 3≤F.degree v ∧ F.degree v≤5) → (degreeVertices F 2).card≤4) := by
  have h := two_support_card hc
  have hp := card_le_card (show twoSupport F ⊆ degreeVertices F 6 from filter_subset _ _)
  refine ⟨by omega,?_⟩
  rintro ⟨v,hv,hv'⟩
  have hh := two_support_capacity hc hv hv'
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.two_support_card
#print axioms Main7A2.Collab.two_support_capacity
#print axioms Main7A2.Collab.two_support_bounded
