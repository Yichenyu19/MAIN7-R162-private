import Main7A2.AuditSpecialDoubleCubic
import Main7A2.CLMZCleanCharge

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A full support adjacent to a cubic and a second vertex of degree
at most four cannot share a further neighbour with that second vertex. -/
theorem second_low_no_common (hc : SevenCritical G) {x y s w : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 4) (hsx : s ≠ x)
    (eys : G.Adj y s) (eyw : G.Adj y w) (esw : G.Adj s w)
    (hxw : x ≠ w) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have e : (FanRoot G x y).Adj y s :=
    (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have f : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hxw.symm eyw.ne.symm).symm
  have g : (FanRoot G x y).Adj s w :=
    fanRoot_adj_of_ne esw hsx eys.ne.symm
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e esw.ne.symm (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hs hxw hsx.symm eys.ne φ γ hpx hpy f hf g
  exact φ.proper g e.symm eyw.ne.symm
    (hg.trans ((φ.symmetric e).symm.trans he).symm)

/-- The five other physical neighbours of a double-cubic centre are
full and have no cubic neighbour. No five-vertex path lemma is used. -/
theorem double_cubic_neighbour_clean (hc : SevenCritical G) {x y s w : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3) (hsx : s ≠ x) (eys : G.Adj y s)
    (eyw : G.Adj y w) (hwx : w ≠ x) (hws : w ≠ s) :
    G.degree w = 7 ∧ (∀ z, G.Adj w z → G.degree z ≠ 3) := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have e : (FanRoot G x y).Adj y s :=
    (fanRoot_adj_of_ne eys.symm hsx eys.ne.symm).symm
  have f : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hw7 : G.degree w = 7 := by
    let N := (G.neighborFinset y).erase x
    let A := (G.neighborFinset y).filter (fun v => G.degree v = 7 ∧ v ≠ x)
    have hN : N.card = 6 := by
      dsimp [N]
      rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 hxy.symm),
        SimpleGraph.card_neighborFinset_eq_degree,hy]
    have hsN : s ∈ N := mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
    have hsub : A ⊆ N.erase s := by
      intro v hv
      obtain ⟨ha,h7,hn⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun h => by rw [h,hs] at h7; omega,mem_erase.mpr ⟨hn,ha⟩⟩
    have hA := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + A.card at hA
    have hcard := card_erase_of_mem hsN
    have hsame := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hwA : w ∈ A := hsame.symm ▸
      (mem_erase.mpr ⟨hws,mem_erase.mpr ⟨hwx,(G.mem_neighborFinset y w).2 eyw⟩⟩)
    exact (mem_filter.mp hwA).2.1
  refine ⟨hw7,?_⟩
  intro z ewz hz
  have hzx : z ≠ x := by
    intro h
    subst z
    exact second_low_no_common hc eys.symm hs hy (by omega) hsx.symm hxy.symm eyw ewz.symm hws.symm
  have hzy : z ≠ y := by intro h; subst z; omega
  let a : Arm G x y := ⟨w,z,hwx.symm,hzx.symm,hzy.symm,hz,f,
    fanRoot_adj_of_ne ewz.symm hzx hzy⟩
  exact double_cubic_excludes_remote_arm hc hxy hx hy hs hsx φ γ hpx hpy e a hws

/-- All five other neighbours of a double-cubic centre are genuinely
CLMZ-clean in the pure 3/6/7 degree region. -/
theorem double_cubic_five_clean (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3) (hsx : s ≠ x) (eys : G.Adj y s) :
    ∃ D : Finset V, D.card = 5 ∧
      ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  let N := (G.neighborFinset y).erase x
  let D := N.erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ N := mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 6 := by
    dsimp [N]
    rw [card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hD : D.card = 5 := by
    dsimp [D]
    rw [card_erase_of_mem hsN,hN]
  refine ⟨D,hD,?_⟩
  intro w hw
  obtain ⟨hws,hwN⟩ := mem_erase.mp hw
  obtain ⟨hwx,hwn⟩ := mem_erase.mp hwN
  have eyw := (G.mem_neighborFinset y w).1 hwn
  obtain ⟨hw7,hno⟩ := double_cubic_neighbour_clean hc hxy hx hy hs hsx eys eyw hwx hws
  refine ⟨eyw,hw7,Finset.card_eq_zero.mpr ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨e,hle⟩ := (mem_lowHits G w v).1 hv
  rcases hd v with h | h | h
  · exact hno v e h
  · omega
  · omega

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.second_low_no_common
#print axioms Main7A2.AuditSpecial.double_cubic_neighbour_clean
#print axioms Main7A2.AuditSpecial.double_cubic_five_clean
