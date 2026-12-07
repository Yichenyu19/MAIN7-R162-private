import Main7A2.AuditSpecialFullLink

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The second low neighbour and two remote low endpoints cannot
coexist on distinct physical stems. All three full missing sets
would have to fit, disjointly, into the same six-colour pool. -/
theorem special_no_two_remote_in_table (hc : SevenCritical G) {x y s w z u t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : G.degree t ≤ 4) (hxu : x ≠ u) (hxt : x ≠ t) (hyt : y ≠ t)
    (hws : w ≠ s) (hus : u ≠ s) (hwu : w ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (a : (FanRoot G x y).Adj y u) (b : (FanRoot G x y).Adj t u) : False := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have ha : φ.colour a ≠ γ := fun h => φ.proper a e hus (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy f hf g
  have hb := AuditTight.remote_low_arm_colour hc hxy hx hy ht hxu hxt hyt φ γ hpx hpy a ha b
  let A := φ.retainedMissing univ s
  let B := φ.retainedMissing univ z
  let C := φ.retainedMissing univ t
  let U := (univ : Finset (Fin 7)).erase γ
  have hAB : Disjoint A B := second_low_remote_missing_disjoint hc hxy hx hy
    hs hsx hz hxw hxz hyz hws φ γ hpx hpy e f g
  have hAC : Disjoint A C := second_low_remote_missing_disjoint hc hxy hx hy
    hs hsx ht hxu hxt hyt hus φ γ hpx hpy e a b
  have hBC : Disjoint B C := special_two_remote_disjoint hc hxy hx hy
    hs hsx hz hxw hxz hyz ht hxu hxt hyt hws hus hwu φ γ hpx hpy e f g a b
  have hsub {v p : V} (d : (FanRoot G x y).Adj v p) (hd : φ.colour d = γ) :
      φ.retainedMissing univ v ⊆ U := by
    intro m hm
    apply mem_erase.mpr
    exact ⟨fun h => (mem_filter.mp hm).2 d (hd.trans h.symm),mem_univ _⟩
  have hAU : A ⊆ U := hsub e.symm ((φ.symmetric e).symm.trans he)
  have hBU : B ⊆ U := hsub g hg
  have hCU : C ⊆ U := hsub b hb
  have hUnion : Disjoint (A ∪ B) C := by
    apply Finset.disjoint_left.mpr
    intro m hm hc'
    rcases mem_union.mp hm with h | h
    · exact Finset.disjoint_left.mp hAC h hc'
    · exact Finset.disjoint_left.mp hBC h hc'
  have hU : U.card = 6 := by simp [U]
  have hcard := card_le_card (Finset.union_subset (Finset.union_subset hAU hBU) hCU)
  rw [card_union_of_disjoint hUnion,card_union_of_disjoint hAB,hU] at hcard
  have hsa := φ.degree_add_fanMissing hxy s
  have hzb := φ.degree_add_fanMissing hxy z
  have htc := φ.degree_add_fanMissing hxy t
  simp only [hsx,e.ne.symm,or_self,ite_false,Nat.add_zero] at hsa
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hzb
  simp only [hxt.symm,hyt.symm,or_self,ite_false,Nat.add_zero] at htc
  change G.degree s + A.card = 7 at hsa
  change G.degree z + B.card = 7 at hzb
  change G.degree t + C.card = 7 at htc
  omega

/-- Physical formulation: a special centre has at most one other
support leading to a remote vertex of degree at most four. -/
theorem special_no_two_remote (hc : SevenCritical G) {x y s w z u t : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (ht : G.degree t ≤ 4) (hxu : x ≠ u) (hxt : x ≠ t) (hyt : y ≠ t)
    (hws : w ≠ s) (hus : u ≠ s) (hwu : w ≠ u)
    (e : G.Adj y s)
    (f : G.Adj y w) (g : G.Adj z w)
    (a : G.Adj y u) (b : G.Adj t u) : False := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  exact special_no_two_remote_in_table hc hxy hx hy hs hsx hz hxw hxz hyz
    ht hxu hxt hyt hws hus hwu φ γ hpx hpy
    (fanRoot_adj_of_ne e.symm hsx e.ne.symm).symm
    (fanRoot_adj_of_ne f.symm hxw.symm f.ne.symm).symm
    (fanRoot_adj_of_ne g hxz.symm hyz.symm)
    (fanRoot_adj_of_ne a.symm hxu.symm a.ne.symm).symm
    (fanRoot_adj_of_ne b hxt.symm hyt.symm)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.special_no_two_remote_in_table
#print axioms Main7A2.AuditSpecial.special_no_two_remote
