import Main7A2.CollabMinFourOrderClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_no_four_five (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    {a b : V} (ha : G.degree a=4) (hb : G.degree b=5)
    (e : G.Adj a b) : False := by
  have hp := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq ha
  rw [← fullRow_eq_neighboursOfDegree6] at hp
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(FullRow G a).card by omega)
  have hq2 := hp.2 q hq
  have hqA := (mem_filter.mp hq).1
  have eaq := (G.mem_neighborFinset a q).1 hqA
  let N := SixDensityR5.neighboursOfDegree G 4 q
  have ham : a∈N := (neighboursOfDegree_mem (G:=G) 4 q a).2 ⟨eaq.symm,ha⟩
  have hn : 0<(N.erase a).card := by
    rw [card_erase_of_mem ham]
    change 0<(SixDensityR5.neighboursOfDegree G 4 q).card-1
    omega
  obtain ⟨z,hz⟩ := card_pos.mp hn
  obtain ⟨hza,hzN⟩ := mem_erase.mp hz
  obtain ⟨eqz,hz4⟩ := (neighboursOfDegree_mem (G:=G) 4 q z).1 hzN
  have hprivate := quartic_three_full_shared_unique hc ha hb e.symm hp.1 hq eqz (by omega) hza
  have hpos : 0<((FullRow G a).erase q).card := by
    rw [card_erase_of_mem hq,hp.1]
    decide
  obtain ⟨p,hp'⟩ := card_pos.mp hpos
  have hp2 := hp.2 p (mem_erase.mp hp').2
  have hsub : SixDensityR5.neighboursOfDegree G 4 p⊆{a} := by
    intro w hw
    obtain ⟨epw,hw4⟩ := (neighboursOfDegree_mem (G:=G) 4 p w).1 hw
    exact mem_singleton.mpr (hprivate p hp' w epw (by omega))
  have hle := card_le_card hsub
  simp only [card_singleton] at hle
  omega

theorem min_four_equality_quartic_partner (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    {a : V} (ha : G.degree a=4) :
    ∃ b, G.Adj a b ∧ G.degree b=4 ∧
      ∀ z, G.Adj a z → G.degree z≠6 → z=b := by
  have hp := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq ha
  rw [← fullRow_eq_neighboursOfDegree6] at hp
  have hs : FullRow G a⊆G.neighborFinset a := filter_subset _ _
  have hcard : ((G.neighborFinset a)\FullRow G a).card=1 := by
    rw [card_sdiff_of_subset hs,G.card_neighborFinset_eq_degree,ha,hp.1]
  obtain ⟨b,hb⟩ := card_eq_one.mp hcard
  have hb' : b∈G.neighborFinset a\FullRow G a := by rw [hb]; simp
  obtain ⟨hbN,hbF⟩ := mem_sdiff.mp hb'
  have e := (G.mem_neighborFinset a b).1 hbN
  have hb6 : G.degree b≠6 := fun h => hbF (mem_filter.mpr ⟨hbN,h⟩)
  have hb5 : G.degree b≠5 := fun h => min_four_equality_no_four_five hc hmin heq ha h e
  refine ⟨b,e,?_,?_⟩
  · have := hmin b
    have := hc.degree_le_six b
    omega
  · intro z ez hz
    have hzN := (G.mem_neighborFinset a z).2 ez
    have hzF : z∉FullRow G a := fun h => hz (mem_filter.mp h).2
    have hz' := mem_sdiff.mpr ⟨hzN,hzF⟩
    rw [hb] at hz'
    exact mem_singleton.mp hz'

theorem min_four_equality_same_support (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ)
    {a b : V} (ha : G.degree a=4) (hb : G.degree b=4) (e : G.Adj a b) :
    FullRow G a=FullRow G b := by
  have hpa := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq ha
  have hpb := SixDensityR5.full_neighbour_pattern_at_equality G
    (edge_minimal hc) hc.degree_le_six hmin (six_density_four_privacy hc) heq hb
  rw [← fullRow_eq_neighboursOfDegree6] at hpa hpb
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨hqN,hq6⟩ := mem_filter.mp hq
    have eaq := (G.mem_neighborFinset a q).1 hqN
    have hq2 := hpa.2 q hq
    let N := SixDensityR5.neighboursOfDegree G 4 q
    have ham : a∈N := (neighboursOfDegree_mem (G:=G) 4 q a).2 ⟨eaq.symm,ha⟩
    have hpos : 0<(N.erase a).card := by
      rw [card_erase_of_mem ham]
      change 0<(SixDensityR5.neighboursOfDegree G 4 q).card-1
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hpos
    obtain ⟨hza,hzN⟩ := mem_erase.mp hz
    obtain ⟨eqz,hz4⟩ := (neighboursOfDegree_mem (G:=G) 4 q z).1 hzN
    have hzb := (four_pair_support_private hc ha hb e.symm hq6 eaq eqz (by omega)).resolve_left hza
    rw [hzb] at eqz
    exact mem_filter.mpr ⟨(G.mem_neighborFinset b q).2 eqz.symm,hq6⟩
  · rw [hpa.1,hpb.1]

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_no_four_five
#print axioms Main7A2.Collab.min_four_equality_quartic_partner
#print axioms Main7A2.Collab.min_four_equality_same_support
