import Main7A2.AuditFiveFiveLinks
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_five_root_coverage (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) :
    ∀ m : Fin 7, m ≠ γ → φ.Missing x m ∨ φ.Missing y m := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have ha := φ.degree_add_fanMissing hxy x
  have hb := φ.degree_add_fanMissing hxy y
  simp only [hx,true_or,ite_true] at ha
  simp only [hy,or_true,ite_true] at hb
  change 5 + A.card = 8 at ha
  change 5 + B.card = 8 at hb
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro m hm hn
    exact hc.no_seven_colour ⟨φ.restoreEdge m (by simpa [A,retainedMissing] using hm)
      (by simpa [B,retainedMissing] using hn)⟩
  have hs : A ∪ B ⊆ (univ : Finset (Fin 7)).erase γ := by
    intro m hm
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    subst m
    rcases mem_union.mp hm with h | h
    · exact hpx (by simpa [A,retainedMissing] using h)
    · exact hpy (by simpa [B,retainedMissing] using h)
  have he : A ∪ B = (univ : Finset (Fin 7)).erase γ := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [card_union_of_disjoint hd,card_erase_of_mem (mem_univ γ),card_univ,Fintype.card_fin]
    omega
  intro m hm
  have hu : m ∈ A ∪ B := by rw [he]; simp [hm]
  rcases mem_union.mp hu with h | h
  · exact .inl (by simpa [A,retainedMissing] using h)
  · exact .inr (by simpa [B,retainedMissing] using h)

private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

theorem five_five_retained_remote_card (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hyw : y ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ) :
    (((lowHits G w).erase x).erase y).card ≤ 1 := by
  classical
  let R := ((lowHits G w).erase x).erase y
  have hR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hay,ha'⟩ := mem_erase.mp ha
    obtain ⟨hax,haL⟩ := mem_erase.mp ha'
    obtain ⟨hby,hb'⟩ := mem_erase.mp hb
    obtain ⟨hbx,hbL⟩ := mem_erase.mp hb'
    obtain ⟨ea,da⟩ := (mem_lowHits G w a).1 haL
    obtain ⟨eb,db⟩ := (mem_lowHits G w b).1 hbL
    have ga := fanRoot_adj_of_ne ea hxw.symm hyw.symm
    have gb := fanRoot_adj_of_ne eb hxw.symm hyw.symm
    have ca := five_five_low_arm hc e hx hy hxw hax.symm hay.symm da φ γ hpx hpy f ga hf
    have cb := five_five_low_arm hc e hx hy hxw hbx.symm hby.symm db φ γ hpx hpy f gb hf
    by_contra hn
    exact φ.proper ga gb hn (ca.trans cb.symm)
  exact hR


/-- A retained six-neighbour forbids any common support with a
remote low arm. The three endpoints belong to one physical chain. -/
theorem five_five_six_excludes_common_arm (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj x w)
    (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ γ) : False := by
  classical
  have hleg := five_five_common_arm hc e hx hy hxw hxz hyz hz φ γ hpx hpy f j g
  have hsz : s ≠ z := by intro h; rw [h] at hs; omega
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hsy : s ≠ y := l.ne.symm
  have hsg := five_five_six_missing hc e hx hy hs φ γ hpx hpy l hl
  have hzM := φ.degree_add_fanMissing e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hzM
  obtain ⟨m,hm,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour l} : Finset (Fin 7)).card < (φ.retainedMissing univ z).card by simp; omega)
  have hzm := (mem_filter.mp hm).2
  have hml : m ≠ φ.colour l := fun h => hn (by simp [h])
  have hmg : m ≠ γ := fun h => hzm g.symm ((φ.symmetric g).symm.trans (hleg.trans h.symm))
  have hsm : ¬ φ.Missing s m := by
    intro h
    have hcount := φ.degree_add_fanMissing e s
    simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at hcount
    have hcard : (φ.retainedMissing univ s).card = 1 := by omega
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,h]
      · simp [retainedMissing,hsg]
    have hh := card_le_card hsub
    simp [hmg,hcard] at hh
  obtain ⟨r,hr,hmr,hgr,hrz,hrs⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧ r ≠ z ∧ r ≠ s := by
    rcases five_five_root_coverage hc e hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,hxz,hsx.symm⟩
    · exact ⟨y,.inr rfl,h,hpy,hyz,hsy.symm⟩
  have hL := five_five_six_link hc e hx hy hs φ γ m hpx hpy l hl hml.symm hr hmr
  have hZ := five_five_common_arm_link hc e hx hy hxw hxz hyz hz φ γ m hpx hpy f j g hzm hr hmr
  have hep : ∃! v, (φ.twoColour m γ).Adj s v := by
    obtain ⟨v,ev,hv⟩ := φ.exists_colour_of_not_missing hsm
    refine ⟨v,⟨ev,.inl hv⟩,?_⟩
    rintro u ⟨eu,hu | hu⟩
    · by_contra hn
      exact φ.proper eu ev hn (hu.trans hv.symm)
    · exact (hsg eu hu).elim
  exact φ.three_kempe_ends_separate hrs hrz hsz (endpoint φ hmr hgr) hep
    (endpoint φ hzm (fun h => h g.symm ((φ.symmetric g).symm.trans hleg)))
    hL.symm hZ.symm

theorem five_five_six_retained_support_good (hc : SevenCritical G)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hyw : y ≠ w) (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ)
    (l : (FanRoot G x y).Adj y s) (hl : φ.colour l ≠ γ) :
    (lowHits G w).card ≤ 2 := by
  classical
  by_contra hn
  let R := ((lowHits G w).erase x).erase y
  have hR : R.card ≤ 1 := five_five_retained_remote_card hc e hx hy hxw hyw φ γ hpx hpy f hf
  have hxs : x ∈ lowHits G w := by
    by_contra h
    have hs : lowHits G w ⊆ insert y R := by
      intro v hv
      by_cases he : v = y
      · simp [he]
      · exact mem_insert_of_mem (mem_erase.mpr ⟨he,mem_erase.mpr ⟨fun q => h (q ▸ hv),hv⟩⟩)
    have h' := card_le_card hs
    have h'' := card_insert_le y R
    omega
  have hsub : lowHits G w ⊆ ({x,y} : Finset V) ∪ R := by
    intro v hv
    by_cases h1 : v = x
    · exact mem_union_left _ (by simp [h1])
    by_cases h2 : v = y
    · exact mem_union_left _ (by simp [h2])
    exact mem_union_right _ (mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hv⟩⟩)
  have h' := card_le_card hsub
  have h'' := card_union_le ({x,y} : Finset V) R
  have hpair : ({x,y} : Finset V).card = 2 := by simp [e.ne]
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
  obtain ⟨hzx,hzL⟩ := mem_erase.mp hz'
  obtain ⟨ewz,dz⟩ := (mem_lowHits G w z).1 hzL
  have exw := ((mem_lowHits G w x).1 hxs).1.symm
  have j := fanRoot_spoke_iff.mpr ⟨exw,hyw.symm⟩
  have g := fanRoot_adj_of_ne ewz hxw.symm hyw.symm
  exact five_five_six_excludes_common_arm hc e hx hy hxw hzx.symm hzy.symm dz hs φ γ hpx hpy f j g l hl

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_five_root_coverage
#print axioms Main7A2.AuditSpecial.five_five_retained_remote_card
#print axioms Main7A2.AuditSpecial.five_five_six_excludes_common_arm
#print axioms Main7A2.AuditSpecial.five_five_six_retained_support_good
