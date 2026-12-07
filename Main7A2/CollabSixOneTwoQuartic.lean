import Main7A2.CollabSixOneTwo
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A support shared by two distinct cubic owners cannot meet a quartic. -/
theorem two_cubic_no_quartic_support (hc : SixCritical G)
    {a b c q : V} (ha : G.degree a=3) (hb : G.degree b=3)
    (hd : a≠b) (hc4 : G.degree c=4)
    (ea : G.Adj q a) (eb : G.Adj q b) (ec : G.Adj q c) : False := by
  classical
  have h3 : ({a,b}:Finset V) ⊆ (degreeVertices G 3).filter (G.Adj q) := by
    intro v hv
    rcases mem_insert.mp hv with h|h
    · subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,ea⟩
    · rw [mem_singleton] at h
      subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,eb⟩
  have h4 : ({c}:Finset V) ⊆ (degreeVertices G 4).filter (G.Adj q) := by
    intro v hv
    rw [mem_singleton] at hv
    subst v
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc4⟩,ec⟩
  have h3c := card_le_card h3
  have h4c := card_le_card h4
  rw [card_insert_of_notMem (by simpa using hd),card_singleton] at h3c
  rw [card_singleton] at h4c
  have h := six_mixed_row hc q
  simp only [r35c_neighboursIn_card] at h
  omega

/-- Two cubic full rows overlap in at least two active vertices when
only four active supports are available. A third (quartic) owner
cannot have three active neighbours. -/
theorem four_active_two_cubic_no_quartic (hc : SixCritical G)
    {a b c : V} (ha : G.degree a=3) (hb : G.degree b=3) (hab : a≠b)
    (hc4 : G.degree c=4)
    (hA : 3≤(FullRow G a).card) (hB : 3≤(FullRow G b).card)
    (hC : 3≤(FullRow G c).card) (hR : (activeSix G).card≤4) : False := by
  classical
  let A := FullRow G a
  let B := FullRow G b
  let C := FullRow G c
  let R := activeSix G
  have haR : A⊆R := fullRow_active_subset hc (by omega) (by omega)
  have hbR : B⊆R := fullRow_active_subset hc (by omega) (by omega)
  have hcR : C⊆R := fullRow_active_subset hc (by omega) (by omega)
  have hU := card_le_card (union_subset haR hbR)
  have hi := card_union_add_card_inter A B
  have hdis : Disjoint (A∩B) C := by
    apply disjoint_left.mpr
    intro q hq hcq
    obtain ⟨hqa,hqb⟩ := mem_inter.mp hq
    exact two_cubic_no_quartic_support hc ha hb hab hc4
      ((G.mem_neighborFinset a q).1 (mem_filter.mp hqa).1).symm
      ((G.mem_neighborFinset b q).1 (mem_filter.mp hqb).1).symm
      ((G.mem_neighborFinset c q).1 (mem_filter.mp hcq).1).symm
  have hsub : (A∩B)∪C⊆R := union_subset (inter_subset_left.trans haR) hcR
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hh
  change 3≤A.card at hA
  change 3≤B.card at hB
  change 3≤C.card at hC
  change R.card≤4 at hR
  omega

/-- The one-two residual reduces to a single degree profile. -/
theorem one_two_unique_bad_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=1) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2) :
    (degreeClass G 3).card=2 ∧ (degreeClass G 4).card=0 ∧
      (degreeClass G 6).card=9 ∧ (activeSix G).card=3 := by
  classical
  rcases one_two_bad_profiles hc h2 hQ hbad with h|⟨h3,h4,h6,hR⟩
  · exact h
  obtain ⟨a,b,hab,hs⟩ := card_eq_two.mp h3
  obtain ⟨c,hc'⟩ := card_eq_one.mp h4
  have ha : G.degree a=3 := (mem_degreeClass G a 3).1 (by rw [hs]; simp)
  have hb : G.degree b=3 := (mem_degreeClass G b 3).1 (by rw [hs]; simp)
  have hc4 : G.degree c=4 := (mem_degreeClass G c 4).1 (by rw [hc']; simp)
  exact (four_active_two_cubic_no_quartic hc ha hb hab hc4
    (one_two_no_two_full hc h2 hQ hbad (by omega) (by omega))
    (one_two_no_two_full hc h2 hQ hbad (by omega) (by omega))
    (one_two_no_two_full hc h2 hQ hbad (by omega) (by omega)) (by omega)).elim

end Main7A2.Collab
#print axioms Main7A2.Collab.two_cubic_no_quartic_support
#print axioms Main7A2.Collab.four_active_two_cubic_no_quartic
#print axioms Main7A2.Collab.one_two_unique_bad_profile
