import Main7A2.AuditSpecialMultiArm

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every other neighbour of a double-cubic centre is full and has
no neighbour of degree at most four, without restricting the degree
domain of the entire graph. -/
theorem double_cubic_neighbour_no_le_four (hc : SevenCritical G)
    {x y s w : V} (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s = 3) (hsx : s ≠ x) (eys : G.Adj y s)
    (eyw : G.Adj y w) (hwx : w ≠ x) (hws : w ≠ s) :
    G.degree w = 7 ∧ ∀ z, G.Adj w z → 4 < G.degree z := by
  obtain ⟨hw7,hno⟩ := double_cubic_neighbour_clean hc hxy hx hy hs hsx eys eyw hwx hws
  refine ⟨hw7,?_⟩
  intro z ewz
  by_contra hn
  have hz : G.degree z ≤ 4 := by omega
  have hzx : z ≠ x := by
    intro h
    subst z
    exact hno x ewz hx
  have hzy : z ≠ y := by intro h; subst z; omega
  have h := special_remote_degree_sum hc hxy hx hy (by omega) hsx hz
    hwx.symm hzx.symm hzy.symm hws eys eyw ewz.symm
  omega

/-- Absence of degree five alone makes the five other neighbours of
a double-cubic centre genuinely CLMZ-clean, including when quartics
occur elsewhere. -/
theorem double_cubic_five_clean_no_five (hc : SevenCritical G)
    (h5 : ∀ v : V, G.degree v ≠ 5)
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
  obtain ⟨hw7,hno⟩ := double_cubic_neighbour_no_le_four hc hxy hx hy hs hsx eys eyw hwx hws
  refine ⟨eyw,hw7,Finset.card_eq_zero.mpr ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨e,hle⟩ := (mem_lowHits G w v).1 hv
  have hgt := hno v e
  have hneq := h5 v
  omega

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.double_cubic_neighbour_no_le_four
#print axioms Main7A2.AuditSpecial.double_cubic_five_clean_no_five
