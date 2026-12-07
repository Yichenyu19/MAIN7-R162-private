import Main7A2.CollabSixActiveCapacity
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- With two degree-two owners, every cubic has exactly two active
full neighbours and a degree-five neighbour. -/
theorem two_owners_cubic_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2)
    (hQ : (degreeClass G 6).card≤10) {a : V} (ha : G.degree a=3) :
    (activeSix G).card=2 ∧
      (G.neighborFinset a).filter (fun q => G.degree q=6)=activeSix G ∧
      ∃ b, G.Adj a b ∧ G.degree b=5 := by
  classical
  let T := (G.neighborFinset a).filter (fun q => G.degree q=6)
  have hs : T ⊆ activeSix G := by
    intro q hq
    obtain ⟨eq,hq6⟩ := mem_filter.mp hq
    exact active_full_neighbour hc (by omega) (by omega) hq6 ((G.mem_neighborFinset a q).mp eq)
  have hT : 2≤T.card := full_neighbours_two hc a
  have hR := (two_owners_active_bound hc h2 hQ).1
  have hh := card_le_card hs
  have he : T=activeSix G := eq_of_subset_of_card_le hs (by omega)
  have hcard : T.card=2 := by omega
  refine ⟨by omega,he,?_⟩
  have hN : (G.neighborFinset a).card=3 := by rw [G.card_neighborFinset_eq_degree,ha]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0<((G.neighborFinset a) \ T).card by
    rw [card_sdiff_of_subset (filter_subset _ _),hN,hcard]; decide)
  obtain ⟨hbN,hbT⟩ := mem_sdiff.mp hb
  have e := (G.mem_neighborFinset a b).mp hbN
  have hb6 : G.degree b≠6 := fun h => hbT (mem_filter.mpr ⟨hbN,h⟩)
  have hd := (sixCritical_edgeMinimal hc).adj_degree_sum_ge e
  have hcap := hc.degree_le_six b
  exact ⟨b,e,by omega⟩

/-- The tight cubic-five edge forces the two available supports
to be private. Thus there is no second cubic or quartic. -/
theorem two_owners_cubic_unique (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2)
    (hQ : (degreeClass G 6).card≤10) {a : V} (ha : G.degree a=3)
    {z : V} (hz3 : 3≤G.degree z) (hz4 : G.degree z≤4) : z=a := by
  classical
  obtain ⟨_,hrow,b,eb,hb⟩ := two_owners_cubic_row hc h2 hQ ha
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<((G.neighborFinset z).filter
    (fun w => G.degree w=6)).card by have := full_neighbours_two hc z; omega)
  obtain ⟨hqN,hq6⟩ := mem_filter.mp hq
  have ez := (G.mem_neighborFinset z q).mp hqN
  have hqR := active_full_neighbour hc hz3 hz4 hq6 ez
  rw [← hrow] at hqR
  have ea := (G.mem_neighborFinset a q).mp (mem_filter.mp hqR).1
  exact three_with_five_private hc ha hb eb.symm hq6 ea ez.symm hz4

/-- In this branch the full count is ten and the cubic is the only
non-two low vertex. Hence the only density residue is excess two. -/
theorem two_owners_cubic_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2)
    (hQ : (degreeClass G 6).card≤10) {a : V} (ha : G.degree a=3) :
    (degreeClass G 3).card=1 ∧ (degreeClass G 4).card=0 ∧
      (degreeClass G 6).card=10 ∧ inducedExcess G 5 univ=2 := by
  classical
  have h3 : degreeClass G 3={a} := by
    ext z
    constructor
    · intro hz
      have hd := (mem_degreeClass G z 3).1 hz
      exact mem_singleton.mpr (two_owners_cubic_unique hc h2 hQ ha (by omega) (by omega))
    · intro hz
      rw [mem_singleton] at hz
      exact (mem_degreeClass G z 3).2 (hz.symm ▸ ha)
  have h4 : degreeClass G 4=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hd := (mem_degreeClass G z 4).1 hz
    have he := two_owners_cubic_unique hc h2 hQ ha (z := z) (by omega) (by omega)
    rw [he,ha] at hd
    omega
  have h3c : (degreeClass G 3).card=1 := by rw [h3,card_singleton]
  have h4c : (degreeClass G 4).card=0 := by rw [h4,card_empty]
  have hR := (two_owners_cubic_row hc h2 hQ ha).1
  have hC := two_clean_four hc (by omega)
  have hpop := active_six_card hc
  have h6 : (degreeClass G 6).card=10 := by omega
  have hx := SixDensityLocal.excess_layers hc
  rw [h2,h3c,h4c,h6] at hx
  rw [inducedExcess_univ_eq_twice_edges_sub]
  exact ⟨h3c,h4c,h6,by omega⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.two_owners_cubic_row
#print axioms Main7A2.Collab.two_owners_cubic_unique
#print axioms Main7A2.Collab.two_owners_cubic_profile
