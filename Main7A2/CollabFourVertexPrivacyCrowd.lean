import Main7A2.CollabFourVertexPrivacyTwo
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A three-crowd full support supplies two distinct quartic vertices
besides its quartic root. -/
theorem quartic_crowd_two_witnesses {a q : V}
    (ha : G.degree a=4) (hq : G.Adj a q) (hq6 : G.degree q=6)
    (hcrowd : (SixDensityR5.neighboursOfDegree G 4 q).card=3) :
    ∃ z t, z≠a ∧ t≠a ∧ z≠t ∧ G.Adj q z ∧ G.Adj q t ∧
      G.degree z=4 ∧ G.degree t=4 := by
  let N := SixDensityR5.neighboursOfDegree G 4 q
  have hamem : a∈N := (neighboursOfDegree_mem (G:=G) 4 q a).2 ⟨hq.symm,ha⟩
  have hrest : (N.erase a).card=2 := by
    change ((SixDensityR5.neighboursOfDegree G 4 q).erase a).card=2
    rw [card_erase_of_mem hamem,hcrowd] <;> decide
  obtain ⟨z,t,hzt,hpair⟩ := card_eq_two.mp hrest
  have hzN : z∈N.erase a := by rw [hpair]; simp
  have htN : t∈N.erase a := by rw [hpair]; simp
  have hze := mem_erase.mp hzN
  have hte := mem_erase.mp htN
  obtain ⟨ez,hz4⟩ := (neighboursOfDegree_mem (G:=G) 4 q z).mp hze.2
  obtain ⟨et,ht4⟩ := (neighboursOfDegree_mem (G:=G) 4 q t).mp hte.2
  exact ⟨z,t,hze.1,hte.1,hzt,ez,et,hz4,ht4⟩

/-- A full support with three quartic neighbours forces its quartic
root to have at least three full neighbours. -/
theorem crowd_quartic_full_row_ge_three (hc : SixCritical G)
    {a q : V} (ha : G.degree a=4)
    (hq : q∈SixDensityR5.neighboursOfDegree G 6 a)
    (hcrowd : (SixDensityR5.neighboursOfDegree G 4 q).card=3) :
    3≤(FullRow G a).card := by
  have htwo : 2≤(FullRow G a).card := full_neighbours_two hc a
  by_contra hn
  have hrow : (FullRow G a).card=2 := by omega
  have hq' : q∈FullRow G a := by
    rw [fullRow_eq_neighboursOfDegree6]
    exact hq
  obtain ⟨z,t,hza,hta,hzt,eqz,_,hz4,_⟩ :=
    quartic_crowd_two_witnesses (G:=G) ha
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).1
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).2 hcrowd
  have hzEq := quartic_two_full_private hc ha hrow q hq' z eqz (by omega)
  exact hza hzEq

/-- If the quartic root has exactly three full neighbours, crowd
privacy follows from the three-full shared-support lemma. -/
theorem six_density_crowd_private_of_three (hc : SixCritical G)
    {a q : V} (ha : G.degree a=4) (hq : q∈SixDensityR5.neighboursOfDegree G 6 a)
    (hcrowd : (SixDensityR5.neighboursOfDegree G 4 q).card=3)
    (hrow : (FullRow G a).card=3) :
    ∀ p∈SixDensityR5.neighboursOfDegree G 6 a, p≠q →
      (SixDensityR5.neighboursOfDegree G 4 p).card=1 := by
  have ⟨z,t,hza,hta,hzt,eqz,eqt,hz4,ht4⟩ :=
    quartic_crowd_two_witnesses (G:=G) ha
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).1
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).2 hcrowd
  have hno4 : ∀ b, G.Adj a b → G.degree b≠4 :=
    quartic_crowd_excludes_pair hc ha
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).2
      ((neighboursOfDegree_mem (G:=G) 6 a q).1 hq).1 eqz eqt
      (by omega) (by omega) hza hta hzt
  have hN : (G.neighborFinset a).card=4 := by
    rw [G.card_neighborFinset_eq_degree,ha]
  have hTsub : FullRow G a⊆G.neighborFinset a := filter_subset _ _
  have hbpos : 0<((G.neighborFinset a)\FullRow G a).card := by
    rw [card_sdiff_of_subset hTsub,hN,hrow] <;> decide
  obtain ⟨b,hb⟩ := card_pos.mp hbpos
  obtain ⟨hbN,hbT⟩ := mem_sdiff.mp hb
  have eab : G.Adj a b := (G.mem_neighborFinset a b).1 hbN
  have hb6 : G.degree b≠6 := by
    intro h
    exact hbT (mem_filter.mpr ⟨hbN,h⟩)
  have hsum := (edge_minimal hc).adj_degree_sum_ge eab
  have hb5 : G.degree b=5 := by
    have hcap := hc.degree_le_six b
    have hb4 := hno4 b eab
    omega
  have hq' : q∈FullRow G a := by
    rw [fullRow_eq_neighboursOfDegree6]
    exact hq
  have hshared := quartic_three_full_shared_unique hc ha hb5 eab.symm hrow hq' eqz (by omega) hza
  intro p hp hpq
  have hp' : p∈(FullRow G a).erase q := by
    apply mem_erase.mpr
    refine ⟨hpq,?_⟩
    rw [fullRow_eq_neighboursOfDegree6]
    exact hp
  have hsub : SixDensityR5.neighboursOfDegree G 4 p⊆{a} := by
    intro w hw
    obtain ⟨ep,hw4⟩ := (neighboursOfDegree_mem (G:=G) 4 p w).mp hw
    have hwA := hshared p hp' w ep (by omega)
    exact mem_singleton.mpr hwA
  have hamem : a∈SixDensityR5.neighboursOfDegree G 4 p := by
    apply (neighboursOfDegree_mem (G:=G) 4 p a).2
    exact ⟨((neighboursOfDegree_mem (G:=G) 6 a p).mp hp).1.symm,ha⟩
  have hle := card_le_card hsub
  have hpos : 0<(SixDensityR5.neighboursOfDegree G 4 p).card :=
    card_pos.mpr ⟨a,hamem⟩
  simp only [card_singleton] at hle
  omega

/-- A crowd root with any non-full neighbour has exactly three full
neighbours; its crowd-privacy clause is therefore established. -/
theorem six_density_crowd_private_of_nonfull_neighbour (hc : SixCritical G)
    {a q : V} (ha : G.degree a=4) (hq : q∈SixDensityR5.neighboursOfDegree G 6 a)
    (hcrowd : (SixDensityR5.neighboursOfDegree G 4 q).card=3)
    (hmiss : ∃ b, G.Adj a b ∧ G.degree b≠6) :
    ∀ p∈SixDensityR5.neighboursOfDegree G 6 a, p≠q →
      (SixDensityR5.neighboursOfDegree G 4 p).card=1 := by
  have hge := crowd_quartic_full_row_ge_three hc ha hq hcrowd
  obtain ⟨b,hab,hb6⟩ := hmiss
  have hbN : b∈G.neighborFinset a := (G.mem_neighborFinset a b).2 hab
  have hbT : b∉FullRow G a := by
    intro h
    exact hb6 ((mem_filter.mp h).2)
  have hTsub : FullRow G a⊆(G.neighborFinset a).erase b := by
    intro v hv
    exact mem_erase.mpr ⟨fun h => hbT (h ▸ hv),filter_subset _ _ hv⟩
  have hle := card_le_card hTsub
  rw [card_erase_of_mem hbN,G.card_neighborFinset_eq_degree,ha] at hle
  have hrow : (FullRow G a).card=3 := by omega
  exact six_density_crowd_private_of_three hc ha hq hcrowd hrow

end Main7A2.Collab
#print axioms Main7A2.Collab.crowd_quartic_full_row_ge_three
#print axioms Main7A2.Collab.six_density_crowd_private_of_three
#print axioms Main7A2.Collab.six_density_crowd_private_of_nonfull_neighbour
