import Main7A2.AuditSpecialPureClosure

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditReceiver
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

/-- At a cubic--full root with a second low neighbour, the actual
remote low endpoint and the second low neighbour have disjoint entire
missing palettes, including the stem colour. -/
theorem second_low_remote_missing_disjoint (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w) :
    Disjoint (φ.retainedMissing univ s) (φ.retainedMissing univ z) := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy f hf g
  have hes : φ.colour e.symm = γ := (φ.symmetric e).symm.trans he
  have hsz : s ≠ z := by
    intro h
    subst z
    exact φ.proper g e.symm f.ne.symm (hg.trans hes.symm)
  apply Finset.disjoint_left.mpr
  intro m hms hmz
  have hsm : φ.Missing s m := (mem_filter.mp hms).2
  have hzm : φ.Missing z m := (mem_filter.mp hmz).2
  have hmg : m ≠ γ := fun h => hsm e.symm (hes.trans h.symm)
  obtain ⟨r,hr,hmr,hgr,hrs,hrz⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ s ∧ r ≠ z := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hsx.symm,hxz⟩
    · exact ⟨y,.inr rfl,h,hpy,e.ne,hyz⟩
  have ls := second_low_stem_link hc hxy hx hy hs hsx φ γ m hpx hpy e hsm hr hmr
  have lz : (φ.twoColour m γ).Reachable z r := by
    by_cases hfm : φ.colour f = m
    · have a : (φ.twoColour m γ).Adj z w := ⟨g,.inr hg⟩
      have b : (φ.twoColour m γ).Adj y w := ⟨f,.inl hfm⟩
      have c : (φ.twoColour m γ).Adj y s := ⟨e,.inr he⟩
      exact a.reachable.trans (b.symm.reachable.trans (c.reachable.trans ls))
    · exact AuditTight.remote_low_arm_link hc hxy hx hy hz hxw hxz hyz
        φ γ m hpx hpy f hf hfm g hzm hr hmr
  exact φ.three_kempe_ends_separate hrs hrz hsz
    (endpoint φ hmr hgr) (endpoint φ hsm (fun h => h e.symm hes))
    (endpoint φ hzm (fun h => h g hg)) ls.symm lz.symm

/-- Full missing-set capacity gives degree sum at least eight, one
stronger than the bound obtained by deleting the stem from the slots. -/
theorem second_low_remote_degree_sum (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (e : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w) :
    8 ≤ G.degree s + G.degree z := by
  classical
  have he := second_low_stem_gamma hc hxy hx hy hs hsx φ γ hpx hpy e
  have hf : φ.colour f ≠ γ := fun h => φ.proper f e hws (h.trans he.symm)
  have hg := AuditTight.remote_low_arm_colour hc hxy hx hy hz hxw hxz hyz φ γ hpx hpy f hf g
  have hd := second_low_remote_missing_disjoint hc hxy hx hy hs hsx hz hxw hxz hyz hws
    φ γ hpx hpy e f g
  let A := φ.retainedMissing univ s
  let B := φ.retainedMissing univ z
  let U := (univ : Finset (Fin 7)).erase γ
  have hA : A ⊆ U := by
    intro m hm
    apply mem_erase.mpr
    exact ⟨fun h => (mem_filter.mp hm).2 e.symm ((φ.symmetric e).symm.trans (he.trans h.symm)),
      mem_univ _⟩
  have hB : B ⊆ U := by
    intro m hm
    apply mem_erase.mpr
    exact ⟨fun h => (mem_filter.mp hm).2 g (hg.trans h.symm),mem_univ _⟩
  have hU : U.card = 6 := by simp [U]
  have hcard := card_le_card (Finset.union_subset hA hB)
  rw [card_union_of_disjoint hd,hU] at hcard
  change A.card + B.card ≤ 6 at hcard
  have hsa := φ.degree_add_fanMissing hxy s
  have hzb := φ.degree_add_fanMissing hxy z
  simp only [hsx,e.ne.symm,or_self,ite_false,Nat.add_zero] at hsa
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hzb
  change G.degree s + A.card = 7 at hsa
  change G.degree z + B.card = 7 at hzb
  omega

/-- Physical graph form, independent of any choice of a root table. -/
theorem special_remote_degree_sum (hc : SevenCritical G) {x y s w z : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (hs : G.degree s ≤ 5) (hsx : s ≠ x)
    (hz : G.degree z ≤ 4) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (hws : w ≠ s)
    (e : G.Adj y s) (f : G.Adj y w) (g : G.Adj z w) :
    8 ≤ G.degree s + G.degree z := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx hy φ
  exact second_low_remote_degree_sum hc hxy hx hy hs hsx hz hxw hxz hyz hws
    φ γ hpx hpy (fanRoot_adj_of_ne e.symm hsx e.ne.symm).symm
    (fanRoot_adj_of_ne f.symm hxw.symm f.ne.symm).symm
    (fanRoot_adj_of_ne g hxz.symm hyz.symm)

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.second_low_remote_missing_disjoint
#print axioms Main7A2.AuditSpecial.second_low_remote_degree_sum
#print axioms Main7A2.AuditSpecial.special_remote_degree_sum
