import Main7A2.R55CSaturatedFresh

open Main7 Finset Main7A2.AuditParity Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact physical entry from the only open Hall premise: all four
five-owners have precisely the same five full neighbours. -/
theorem r55c_K45_saturated_entry
    {X Y : Finset V} (hX : X ⊆ degreeClass G 5) (hY : Y ⊆ degreeClass G 7)
    (h4 : X.card = 4) (h5 : Y.card = 5)
    (hAdj : ∀ x ∈ X, ∀ q ∈ Y, G.Adj x q) :
    ∃ (x y a b q : V) (R : FiveSaturation G q x y a b),
      x ≠ y ∧ ¬ G.Adj x y ∧ G.degree y = 5 ∧
      G.neighborFinset x = Y ∧ G.neighborFinset y = Y ∧
      (∀ r, G.Adj x r → FiveSaturation G r x y a b) := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨y,hy,hyn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x}:Finset V).card < X.card by simp; omega)
  have hyx : y ≠ x := fun h => hyn (by simp [h])
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y}:Finset V).card < X.card by rw [card_pair hyx.symm]; omega)
  have hax : a ≠ x := fun h => han (by simp [h])
  have hay : a ≠ y := fun h => han (by simp [h])
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,a}:Finset V).card < X.card by
      have h := card_insert_le x ({y,a}:Finset V)
      rw [card_pair hay.symm] at h
      omega)
  have hbx : b ≠ x := fun h => hbn (by simp [h])
  have hby : b ≠ y := fun h => hbn (by simp [h])
  have hba : b ≠ a := fun h => hbn (by simp [h])
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < Y.card by omega)
  have deg (v : V) (hv : v ∈ X) : G.degree v = 5 := (mem_degreeClass G v 5).1 (hX hv)
  have full (v : V) (hv : v ∈ Y) : G.degree v = 7 := (mem_degreeClass G v 7).1 (hY hv)
  have eqN (v : V) (hv : v ∈ X) : G.neighborFinset v = Y := by
    symm
    apply eq_of_subset_of_card_le
    · exact fun w hw => (G.mem_neighborFinset v w).2 (hAdj v hv w hw)
    · rw [SimpleGraph.card_neighborFinset_eq_degree,deg v hv,h5]
  have make (v : V) (hv : v ∈ Y) : FiveSaturation G v x y a b :=
    r55c_saturation_of_four (full v hv) (deg x hx) (deg y hy) (deg a ha) (deg b hb)
      (hAdj x hx v hv).symm (hAdj y hy v hv).symm
      (hAdj a ha v hv).symm (hAdj b hb v hv).symm
      hyx hax hbx hay.symm hby.symm hba.symm
  refine ⟨x,y,a,b,q,make q hq,hyx.symm,?_,deg y hy,eqN x hx,eqN y hy,?_⟩
  · intro e
    have hm := (G.mem_neighborFinset x y).2 e
    rw [eqN x hx] at hm
    have hh := full y hm
    have hd := deg y hy
    omega
  · intro r e
    have hm := (G.mem_neighborFinset x r).2 e
    rw [eqN x hx] at hm
    exact make r hm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r55c_K45_saturated_entry
