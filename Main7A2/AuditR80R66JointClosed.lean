import Main7A2.AuditR80R66PrefixPrivateClosed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {W : Type*} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]
namespace DoubleStarTable
variable {x y s : W} (T : DoubleStarTable G x y s)

/-- The exact seven-colour one-slot joint restoration lemma:
two distinct counted rows force restoration. -/
theorem joint_restoration (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z)
    {p q : W} (ep : G.Adj x p) (hps : p ≠ s)
    (eq : G.Adj x q) (hqs : q ≠ s) (hpq : p ≠ q)
    (hp : T.Counted p) (hq : T.Counted q) : False := by
  classical
  have hLZ (v w : W) (ev : G.Adj x v) (hvs : v ≠ s)
      (ew : G.Adj x w) (hws : w ≠ s) (hvw : v ≠ w)
      (hvz : T.a v ≠ z) (hwz : T.a w = z)
      (hv : T.Counted v) (hw : T.Counted w) : False := by
    by_cases hyw : G.Adj y w
    · exact T.counted_L_common_Z_impossible hc ex ey hind h ev hvs ew hws hyw hvw hvz hwz hv
    · exact T.counted_L_private_Z_impossible hc ex ey hind h ev hvs ew hws hyw hvw hvz hwz hv hw
  by_cases hpz : T.a p = z
  · have hqz : T.a q ≠ z := fun he => T.a_inj p q ep eq hps hqs hpq (hpz.trans he.symm)
    exact hLZ q p eq hqs ep hps hpq.symm hqz hpz hq hp
  by_cases hqz : T.a q = z
  · exact hLZ p q ep hps eq hqs hpq hpz hqz hp hq
  rcases hp with hp | ⟨hp,e,he,hem⟩ <;> rcases hq with hq | ⟨hq,f,hf,hfm⟩
  · exact T.two_common_L_impossible hc ex ey hind h ep hp hps eq hq hqs hpq hpz hqz
  · have hfz := T.private_L_extra_only_z hc ex ey hind h eq hqs hq hqz hf hfm
    exact T.mixed_L_impossible hc ex ey hind h eq hqs hq ep hp hps hqz hpz (hfz ▸ hfm)
  · have hez := T.private_L_extra_only_z hc ex ey hind h ep hps hp hpz he hem
    exact T.mixed_L_impossible hc ex ey hind h ep hps hp eq hq hqs hpz hqz (hez ▸ hem)
  · have hez := T.private_L_extra_only_z hc ex ey hind h ep hps hp hpz he hem
    have hfz := T.private_L_extra_only_z hc ex ey hind h eq hqs hq hqz hf hfm
    exact T.two_private_L_impossible hc ex ey hind h ep hps hp eq hqs hq hpq hpz hqz
      (hez ▸ hem) (hfz ▸ hfm)

/-- Finset form of R66 lem:joint, with the exact counted physical rows. -/
theorem counted_card_le_one (hc : SevenCritical G) (ex : G.Adj x s) (ey : G.Adj y s)
    (hind : ¬ G.Adj x y) {z : Fin 7} (h : T.OneSlot z) :
    (((G.neighborFinset x).erase s).filter T.Counted).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro p hp q hq
  by_contra hn
  obtain ⟨hpN,hpC⟩ := mem_filter.mp hp
  obtain ⟨hqN,hqC⟩ := mem_filter.mp hq
  exact T.joint_restoration hc ex ey hind h
    ((G.mem_neighborFinset x p).1 (mem_erase.mp hpN).2) (mem_erase.mp hpN).1
    ((G.mem_neighborFinset x q).1 (mem_erase.mp hqN).2) (mem_erase.mp hqN).1 hn hpC hqC

end DoubleStarTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.DoubleStarTable.joint_restoration
#print axioms Main7A2.AuditSpecial.DoubleStarTable.counted_card_le_one
