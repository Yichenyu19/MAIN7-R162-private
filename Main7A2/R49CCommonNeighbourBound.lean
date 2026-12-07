import Main7A2.R49CTrianglePresence
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r49c_full_quartic_common_le_two (hc : SevenCritical G)
    {x y z : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (exz : G.Adj x z) (hyz : y ≠ z) (hz : G.degree z ≤ 4) :
    (G.neighborFinset x ∩ G.neighborFinset z).card ≤ 2 := by
  classical
  let T := G.neighborFinset x ∩ G.neighborFinset z
  by_contra hn
  change ¬ T.card ≤ 2 at hn
  have hn' : 3 ≤ T.card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card < T.card by simp; omega)
  have huv : u ≠ v := fun h => hvu (by simp [h])
  obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,v}:Finset V).card < T.card by rw [card_pair huv]; omega)
  have huw : u ≠ w := fun h => hwn (by simp [h])
  have hvw : v ≠ w := fun h => hwn (by simp [h])
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have data (a : V) (ha : a ∈ T) :
      ∃ hya : y ≠ a, (FanRoot G x y).Adj x a ∧ (FanRoot G x y).Adj a z := by
    obtain ⟨haX,haZ⟩ := mem_inter.mp ha
    have exa := (G.mem_neighborFinset x a).1 haX
    have eza := (G.mem_neighborFinset z a).1 haZ
    have hya : y ≠ a := by
      intro h
      subst a
      have hh := critical_adj_degree_sum G hc eza
      omega
    exact ⟨hya,(fanRoot_adj_of_ne exa.symm exa.ne.symm hya.symm).symm,
      fanRoot_adj_of_ne eza.symm exa.ne.symm hya.symm⟩
  obtain ⟨hyu,g,j⟩ := data u hu
  obtain ⟨hyv,g',j'⟩ := data v hv
  obtain ⟨hyw,l,n⟩ := data w hw
  exact r49c_no_three_triangles hc e hx hy hyz hyu hyv hyw hz huv huw hvw φ
    (fanRoot_adj_of_ne exz.symm exz.ne.symm hyz.symm).symm g j g' j' l n

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_full_quartic_common_le_two
