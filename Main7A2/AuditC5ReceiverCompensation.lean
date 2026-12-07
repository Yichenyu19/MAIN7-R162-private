import Main7A2.AuditSpecialFivePhysicalBound

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Endpoint uniqueness holds even for two arms on the SAME stem. -/
theorem C5_remote_endpoint_unique_physical (hc : SevenCritical G)
    {x y s w z u t : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 5) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : G.degree t ≤ 5) (hxu : x ≠ u) (hxt : x ≠ t) (hyt : y ≠ t)
    (hws : w ≠ s) (hus : u ≠ s)
    (e : G.Adj y s) (f : G.Adj y w) (g : G.Adj z w)
    (j : G.Adj y u) (l : G.Adj t u) : z = t := by
  classical
  have hz5 : G.degree z = 5 := by
    by_contra hn
    exact special_no_remote_le_four hc hxy hx hy (by omega) hsx (by omega)
      hxw hxz hyz hws e f g
  have ht5 : G.degree t = 5 := by
    by_contra hn
    exact special_no_remote_le_four hc hxy hx hy (by omega) hsx (by omega)
      hxu hxt hyt hus e j l
  have hsz : s ≠ z := by
    intro h
    subst z
    exact second_low_no_common_le_five hc hxy hx hy (by omega) hsx e f g hxw
  have hst : s ≠ t := by
    intro h
    subst t
    exact second_low_no_common_le_five hc hxy hx hy (by omega) hsx e j l hxu
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  have e' := (fanRoot_adj_of_ne e.symm hsx e.ne.symm).symm
  have f' := (fanRoot_adj_of_ne f.symm hxw.symm f.ne.symm).symm
  have g' := fanRoot_adj_of_ne g hxz.symm hyz.symm
  have j' := (fanRoot_adj_of_ne j.symm hxu.symm j.ne.symm).symm
  have l' := fanRoot_adj_of_ne l hxt.symm hyt.symm
  have hcard := φ.degree_add_fanMissing hxy y
  simp only [hy,or_true,ite_true] at hcard
  obtain ⟨β,hb⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y).card by omega)
  obtain ⟨ψ,hxp,hyp,hyβ,hsβ⟩ := special_normalize_beta hc hxy hx hy (by omega)
    hsx φ γ β hpx hpy (mem_filter.mp hb).2 e'
  have hsM := ψ.degree_add_fanMissing hxy s
  simp only [hs,hsx,e.ne.symm,or_self,ite_false,Nat.add_zero] at hsM
  let M := (ψ.retainedMissing univ s).erase β
  have hM : M.card = 1 := by
    unfold M
    rw [card_erase_of_mem (show β ∈ ψ.retainedMissing univ s by simp [retainedMissing,hsβ])]
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨haβ,ha'⟩ := mem_erase.mp ha
  have hsa : ψ.Missing s a := (mem_filter.mp ha').2
  have he := second_low_stem_gamma hc hxy hx hy (by omega) hsx ψ γ hxp hyp e'
  have haγ : a ≠ γ := fun h => hsa e'.symm ((ψ.symmetric e').symm.trans (he.trans h.symm))
  let R : C5Root G x y s := ⟨hxy,hx,hy,hs,hsx,e'⟩
  let T : C5Table G x y s γ β a := ⟨ψ,hxp,hyp,hyβ,hsβ,hsa,haβ,haγ⟩
  let P : C5Arm G x y s := ⟨w,z,hz5,hxw,hxz,hyz,hsz,hws,f',g'⟩
  let Q : C5Arm G x y s := ⟨u,t,ht5,hxu,hxt,hyt,hst,hus,j',l'⟩
  have hzt := T.remote_endpoint_unique hc R P Q
  change z = t at hzt
  exact hzt

/-- Actual ordinary private five support, with its unique physical owner. -/
def FiveReceiver (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) : Prop :=
  G.degree w = 7 ∧ ∃ z, G.degree z = 5 ∧ lowHits G w = {z}

/-- The possible nonclean donor of a C5 centre is not lost: it is
an ordinary private five support with exactly one physical low neighbour. -/
theorem C5_other_is_receiver (hc : SevenCritical G)
    {x y s w : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 5) (hsx : s ≠ x)
    (eys : G.Adj y s) (eyw : G.Adj y w)
    (hwx : w ≠ x) (hws : w ≠ s) (hnx : ¬ G.Adj x w)
    (hw7 : G.degree w = 7) :
    (lowHits G w).card = 0 ∨ FiveReceiver G w := by
  classical
  by_cases hL : (lowHits G w).card = 0
  · exact .inl hL
  obtain ⟨z,hz⟩ := card_ne_zero.mp hL
  obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
  have hxz : x ≠ z := by intro h; subst z; exact hnx ewz.symm
  have hyz : y ≠ z := by intro h; subst z; omega
  have hz5 : G.degree z = 5 := by
    by_contra hn
    exact special_no_remote_le_four hc hxy hx hy (by omega) hsx (by omega)
      hwx.symm hxz hyz hws eys eyw ewz.symm
  refine .inr ⟨hw7,z,hz5,?_⟩
  ext t
  rw [mem_singleton]
  constructor
  · intro ht
    obtain ⟨ewt,htle⟩ := (mem_lowHits G w t).1 ht
    have hxt : x ≠ t := by intro h; subst t; exact hnx ewt.symm
    have hyt : y ≠ t := by intro h; subst t; omega
    exact (C5_remote_endpoint_unique_physical hc hxy hx hy hs hsx
      hzle hwx.symm hxz hyz htle hwx.symm hxt hyt hws hws
      eys eyw ewz.symm eyw ewt.symm).symm
  · intro h
    subst t
    exact hz

/-- At least three genuine physical receivers, counting the
possibly nonclean one only through its actual five-owner incidence. -/
theorem C5_three_real_receivers (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hy : G.degree y = 7) (hs : G.degree s = 5) (hsx : s ≠ x)
    (eys : G.Adj y s) :
    ∃ D : Finset V, 3 ≤ D.card ∧
      ∀ w ∈ D, G.Adj y w ∧ G.degree w = 7 ∧
        ((lowHits G w).card = 0 ∨ FiveReceiver G w) := by
  classical
  let N := ((G.neighborFinset y).erase x).erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hsN,card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
  have data (w : V) (hw : w ∈ N) : w ≠ s ∧ w ≠ x ∧ G.Adj y w := by
    obtain ⟨hws,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hw''⟩ := mem_erase.mp hw'
    exact ⟨hws,hwx,(G.mem_neighborFinset y w).1 hw''⟩
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨hwN,hw7,hwx⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun h => by rw [h,hs] at hw7; omega,mem_erase.mpr ⟨hwx,hwN⟩⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  let D := N.filter (fun w => ¬ G.Adj x w)
  let S := N.filter (G.Adj x)
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwN,hwx⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨(data w hwN).2.2.ne.symm,(G.mem_neighborFinset x w).2 hwx⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),
      SimpleGraph.card_neighborFinset_eq_degree,hx] at h
    omega
  have hpart := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + D.card = N.card at hpart
  refine ⟨D,by omega,?_⟩
  intro w hw
  obtain ⟨hwN,hnx⟩ := mem_filter.mp hw
  obtain ⟨hws,hwx,eyw⟩ := data w hwN
  have hwF : w ∈ F := hFN.symm ▸ hwN
  have hw7 := (mem_filter.mp hwF).2.1
  exact ⟨eyw,hw7,C5_other_is_receiver hc hxy hx hy hs hsx eys eyw hwx hws hnx hw7⟩

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_remote_endpoint_unique_physical
#print axioms Main7A2.AuditSpecial.C5_other_is_receiver
#print axioms Main7A2.AuditSpecial.C5_three_real_receivers
