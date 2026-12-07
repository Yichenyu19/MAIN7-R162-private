import Main7A2.R50CHProtectedCubicCut
open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2
open AuditSpecial AuditReceiver
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r50c_private_cubic_owner (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (hw : w ∈ privateCubicSupports G) :
    ∃ z, G.degree z = 3 ∧ G.Adj z w ∧ G.degree w = 7 ∧ lowHits G w = {z} := by
  classical
  obtain ⟨hw7,hpos⟩ := mem_filter.mp (mem_sdiff.mp hw).1
  rw [r35c_neighboursIn_card] at hpos
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
  obtain ⟨hz3,ez⟩ := mem_filter.mp hz
  have hz' := (mem_degreeClass G z 3).1 hz3
  exact ⟨z,hz',ez.symm,(mem_degreeClass G w 7).1 hw7,
    r68_cubic_neighbour_private hc hS hz' ez.symm⟩

def RemoteCubicNeighbours (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Finset V :=
  (privateCubicSupports G).filter (fun w => G.Adj y w ∧ ¬ G.Adj x w)

theorem r50c_remote_cubic_counts (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (hx : G.degree x = 3) (hy : G.degree y = 7) (e : G.Adj x y) :
    (RemoteCubicNeighbours G x y).card ≤ 2 ∧
    (∀ s, G.degree s = 6 → G.Adj y s → (RemoteCubicNeighbours G x y).card ≤ 1) := by
  classical
  let T := RemoteCubicNeighbours G x y
  have arm (w : V) (hw : w ∈ T) : ∃ a : AuditReceiver.Arm G x y, a.w = w := by
    obtain ⟨hwL,eyw,hnx⟩ := mem_filter.mp hw
    obtain ⟨z,hz,ezw,hw7,_⟩ := r50c_private_cubic_owner G hc hS hwL
    have hxw : x ≠ w := by intro h; rw [← h,hx] at hw7; omega
    have hxz : x ≠ z := fun h => hnx (h ▸ ezw)
    have hyz : y ≠ z := by intro h; rw [← h,hy] at hz; omega
    exact ⟨⟨w,z,hxw,hxz,hyz,hz,(fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm,
      fanRoot_adj_of_ne ezw hxz.symm hyz.symm⟩,rfl⟩
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨c,hcx,hcy⟩ := AuditReceiver.exists_shared_colour hc e hx hy φ
  refine ⟨?_,?_⟩
  · by_contra hn
    change ¬ T.card ≤ 2 at hn
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w}:Finset V).card < T.card by simp; omega)
    have hwu : w ≠ u := fun h => hun (by simp [h])
    obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w,u}:Finset V).card < T.card by rw [card_pair hwu]; omega)
    obtain ⟨a,ha⟩ := arm w hw
    obtain ⟨b,hb⟩ := arm u hu
    obtain ⟨d,hd⟩ := arm v hv
    exact AuditReceiver.no_three_remote_arms hc e hx hy φ c hcx hcy a b d
      (by rw [ha,hb]; exact hwu) (by rw [ha,hd]; intro h; exact hvn (by simp [h]))
      (by rw [hb,hd]; intro h; exact hvn (by simp [h]))
  · intro s hs es
    by_contra hn
    change ¬ T.card ≤ 1 at hn
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
      (show ({w}:Finset V).card < T.card by simp; omega)
    obtain ⟨a,ha⟩ := arm w hw
    obtain ⟨b,hb⟩ := arm u hu
    have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
    have hws : w ≠ s := by
      intro h
      have hw7 := (mem_degreeClass G w 7).1
        (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hw).1).1).1
      rw [h,hs] at hw7; omega
    have hus : u ≠ s := by
      intro h
      have hu7 := (mem_degreeClass G u 7).1
        (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu).1).1).1
      rw [h,hs] at hu7; omega
    exact AuditReceiver.no_two_remote_with_six hc e hx hy φ c hcx hcy a b
      (by rw [ha,hb]; intro h; exact hun (by simp [h])) hs
      (fanRoot_adj_of_ne es.symm hsx es.ne.symm).symm
      (by rw [ha]; exact hws) (by rw [hb]; exact hus)

end Main7A2
#print axioms Main7A2.r50c_private_cubic_owner
#print axioms Main7A2.r50c_remote_cubic_counts
