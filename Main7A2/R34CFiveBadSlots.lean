import Main7A2.R34CRetainedFiveLinks
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each bad retained full support carries an actual remote endpoint
and a set of colours linked to their missing root. A C support costs
at least three slots, and any other bad support at least two. -/
theorem five_five_bad_retained_slots (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hw : w ∈ fullNeighbours G y) (hbad : w ∉ GoodFiveSlots G y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ) :
    ∃ z : V, ∃ g : (FanRoot G x y).Adj w z, ∃ L : Finset (Fin 7),
      x ≠ z ∧ y ≠ z ∧ φ.colour g = γ ∧
      (if w ∈ clmzC G then 3 else 2) ≤ L.card ∧
      ∀ m ∈ L, φ.Missing z m ∧ m ≠ γ ∧
        ∀ r : V, (r = x ∨ r = y) → φ.Missing r m →
          (φ.twoColour m γ).Reachable z r := by
  classical
  have hw7 := ((mem_fullNeighbours G y w).1 hw).2
  have hxw : x ≠ w := by intro h; rw [h,hw7] at hx; omega
  by_cases hC : w ∈ clmzC G
  · obtain ⟨_,z,t,hzt,ewz,hz,ewt,ht⟩ := (mem_clmzC G w).1 hC
    have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
    have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
    have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
    have hg := five_five_low_arm hc e hx hy hxw hxz hyz (by omega)
      φ γ hpx hpy f g hf
    let L := (φ.retainedMissing univ z).erase (φ.colour f)
    have hM := φ.degree_add_fanMissing e z
    simp only [hz,hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hM
    have hL := card_erase_le (s := φ.retainedMissing univ z) (a := φ.colour f)
    have hL' : (φ.retainedMissing univ z).card ≤ L.card + 1 := by
      by_cases h : φ.colour f ∈ φ.retainedMissing univ z
      · exact le_of_eq (card_erase_add_one h).symm
      · simp [L,erase_eq_of_notMem h]
    refine ⟨z,g,L,hxz,hyz,hg,?_,?_⟩
    · simp only [if_pos hC]; omega
    · intro m hm
      obtain ⟨hn,hm'⟩ := mem_erase.mp hm
      have hzm := (mem_filter.mp hm').2
      refine ⟨hzm,fun h => hzm g.symm ((φ.symmetric g).symm.trans (hg.trans h.symm)),?_⟩
      intro r hr hmr
      exact five_five_retained_arm_link hc e hx hy hxw hxz hyz (by omega)
        φ γ m hpx hpy f hf hn.symm g hzm hr hmr
  · have hlow : 2 < (lowHits G w).card := by
      by_contra hn
      exact hbad (mem_filter.mpr ⟨hw,by omega,hC⟩)
    let R := ((lowHits G w).erase x).erase y
    have hR : R.card ≤ 1 :=
      five_five_retained_remote_card hc e hx hy hxw f.ne φ γ hpx hpy f hf
    have hxL : x ∈ lowHits G w := by
      by_contra hn
      have hsub : lowHits G w ⊆ insert y R := by
        intro v hv
        by_cases he : v = y
        · simp [he]
        · exact mem_insert_of_mem (mem_erase.mpr ⟨he,mem_erase.mpr ⟨fun q => hn (q ▸ hv),hv⟩⟩)
      have h := card_le_card hsub
      have h' := card_insert_le y R
      omega
    obtain ⟨z,hzL,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({x,y} : Finset V).card < (lowHits G w).card by
        rw [card_pair e.ne]; omega)
    have hxz : x ≠ z := fun h => hn (by simp [← h])
    have hyz : y ≠ z := fun h => hn (by simp [← h])
    obtain ⟨ewz,hz⟩ := (mem_lowHits G w z).1 hzL
    have exw := ((mem_lowHits G w x).1 hxL).1.symm
    have j := fanRoot_spoke_iff.mpr ⟨exw,f.ne.symm⟩
    have g := fanRoot_adj_of_ne ewz hxw.symm f.ne.symm
    have hg := five_five_common_arm hc e hx hy hxw hxz hyz hz φ γ hpx hpy f j g
    have hM := φ.degree_add_fanMissing e z
    simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hM
    refine ⟨z,g,φ.retainedMissing univ z,hxz,hyz,hg,?_,?_⟩
    · simp only [if_neg hC]; omega
    · intro m hm
      have hzm := (mem_filter.mp hm).2
      refine ⟨hzm,fun h => hzm g.symm ((φ.symmetric g).symm.trans (hg.trans h.symm)),?_⟩
      intro r hr hmr
      exact five_five_common_arm_link hc e hx hy hxw hxz hyz hz φ γ m
        hpx hpy f j g hzm hr hmr

/-- Disjointness of slot sets for actual distinct supports. The common
arm colour also certifies distinct physical remote endpoints. -/
theorem five_five_slot_disjoint (hc : SevenCritical G)
    {x y w u z t : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hwu : w ≠ u) (hxz : x ≠ z) (hyz : y ≠ z) (hxt : x ≠ t) (hyt : y ≠ t)
    (g : (FanRoot G x y).Adj w z) (j : (FanRoot G x y).Adj u t)
    (hg : φ.colour g = γ) (hj : φ.colour j = γ)
    (L M : Finset (Fin 7))
    (hL : ∀ m ∈ L, φ.Missing z m ∧ m ≠ γ ∧
      ∀ r : V, (r = x ∨ r = y) → φ.Missing r m → (φ.twoColour m γ).Reachable z r)
    (hM : ∀ m ∈ M, φ.Missing t m ∧ m ≠ γ ∧
      ∀ r : V, (r = x ∨ r = y) → φ.Missing r m → (φ.twoColour m γ).Reachable t r) :
    Disjoint L M := by
  have hzt : z ≠ t := by
    intro h
    subst t
    exact φ.proper g.symm j.symm hwu
      (((φ.symmetric g).symm.trans hg).trans ((φ.symmetric j).symm.trans hj).symm)
  apply disjoint_left.mpr
  intro m hm hn
  obtain ⟨hzm,hmg,hZ⟩ := hL m hm
  obtain ⟨htm,_,hT⟩ := hM m hn
  obtain ⟨r,hr,hmr,hgr,hrz,hrt⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ t := by
    rcases five_five_root_coverage hc e hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hxz,hxt⟩
    · exact ⟨y,.inr rfl,h,hpy,hyz,hyt⟩
  exact φ.three_kempe_ends_separate hrz hrt hzt
    (NearOrbit.endpoint_of_missing_present φ hmr hgr)
    (NearOrbit.endpoint_of_missing_present φ hzm (fun h => h g.symm ((φ.symmetric g).symm.trans hg)))
    (NearOrbit.endpoint_of_missing_present φ htm (fun h => h j.symm ((φ.symmetric j).symm.trans hj)))
    (hZ r hr hmr).symm (hT r hr hmr).symm

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_bad_retained_slots
#print axioms Main7A2.AuditSpecial.five_five_slot_disjoint
