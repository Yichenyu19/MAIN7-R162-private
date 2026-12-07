import Main7A2.R35CMultiLowGate
import Main7A2.AuditC5JointReceiverBudget
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditReceiver.General
open Main7A2.AuditReceiver
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
/-- The two endpoints are physical degree-one vertices of a complete
two-colour component. -/
private theorem endpoint {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

/-- A pair of actual edges from the full root through a remote
support to a cubic endpoint. The support is its physical identity. -/
structure LowArm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  w : V
  z : V
  hxw : x ≠ w
  hxz : x ≠ z
  hyz : y ≠ z
  hz : G.degree z ≤ 4
  stem : (FanRoot G x y).Adj y w
  leg : (FanRoot G x y).Adj z w

def LowArm.slots (a : LowArm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    Finset (Fin 7) := (φ.retainedMissing univ a.z).erase (φ.colour a.stem)

theorem LowArm.slot_mem (a : LowArm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (m : Fin 7) : m ∈ a.slots φ ↔ m ≠ φ.colour a.stem ∧ φ.Missing a.z m := by
  simp [LowArm.slots,retainedMissing]

theorem LowArm.slot_card (a : LowArm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hxy : G.Adj x y) : 2 ≤ (a.slots φ).card := by
  classical
  have h := φ.degree_add_fanMissing hxy a.z
  simp only [a.hxz.symm,a.hyz.symm,or_self,ite_false,Nat.add_zero] at h
  have hdeg := a.hz
  unfold LowArm.slots
  by_cases hm : φ.colour a.stem ∈ φ.retainedMissing univ a.z
  · rw [card_erase_of_mem hm]; omega
  · rw [erase_eq_of_notMem hm]; omega

theorem LowArm.colour_leg (a : LowArm G x y) (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (he : φ.colour a.stem ≠ γ) : φ.colour a.leg = γ :=
  AuditTight.remote_low_arm_colour hc hxy hx hy a.hz
    a.hxw a.hxz a.hyz φ γ hpx hpy a.stem he a.leg

theorem LowArm.slots_subset (a : LowArm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (hl : φ.colour a.leg = γ) :
    a.slots φ ⊆ (univ : Finset (Fin 7)).erase γ := by
  intro m hm
  apply mem_erase.mpr
  refine ⟨?_,mem_univ _⟩
  intro he
  subst m
  exact ((a.slot_mem φ γ).1 hm).2 a.leg hl

/-- Two different physical supports with non-gamma stems have
different low endpoints and disjoint sets of actual linked colours. -/
theorem arm_slots_disjoint (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : LowArm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ) :
    Disjoint (a.slots φ) (b.slots φ) := by
  classical
  have hla := a.colour_leg hc hxy hx hy φ γ hpx hpy ha
  have hlb := b.colour_leg hc hxy hx hy φ γ hpx hpy hb
  have hz : a.z ≠ b.z := by
    intro he
    have e : (FanRoot G x y).Adj a.z b.w := he ▸ b.leg
    have hcol : φ.colour e = γ := by simpa [e,he] using hlb
    exact φ.proper a.leg e hab (hla.trans hcol.symm)
  apply Finset.disjoint_left.mpr
  intro m hma hmb
  obtain ⟨hca,hza⟩ := (a.slot_mem φ m).1 hma
  obtain ⟨hcb,hzb⟩ := (b.slot_mem φ m).1 hmb
  have hmg : m ≠ γ := fun he => hza a.leg (hla.trans he.symm)
  have hroot := root_coverage hc hxy hx hy φ γ hpx hpy m hmg
  obtain ⟨r,hr,hmr,hgr,hra,hrb⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧
        r ≠ a.z ∧ r ≠ b.z := by
    rcases hroot with h | h
    · exact ⟨x,.inl rfl,h,hpx,a.hxz,b.hxz⟩
    · exact ⟨y,.inr rfl,h,hpy,a.hyz,b.hyz⟩
  have la := AuditTight.remote_low_arm_link hc hxy hx hy a.hz
    a.hxw a.hxz a.hyz φ γ m hpx hpy a.stem ha hca.symm a.leg hza hr hmr
  have lb := AuditTight.remote_low_arm_link hc hxy hx hy b.hz
    b.hxw b.hxz b.hyz φ γ m hpx hpy b.stem hb hcb.symm b.leg hzb hr hmr
  have ea := endpoint φ hza (fun h => h a.leg hla)
  have eb := endpoint φ hzb (fun h => h b.leg hlb)
  have er := endpoint φ hmr hgr
  exact φ.three_kempe_ends_separate hra hrb hz er ea eb la.symm lb.symm


private theorem endpoint' {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : φ.Missing v m) (hg : ¬ φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hg
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (hm f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem endpoint_rev {P : SimpleGraph V} (φ : ProperEdgeColouring P 7)
    {v : V} {m γ : Fin 7} (hm : ¬ φ.Missing v m) (hg : φ.Missing v γ) :
    ∃! w, (φ.twoColour m γ).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hm
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hg f hf).elim

/-- A six-neighbour on a non-gamma stem occupies five link slots and
excludes even one cubic remote arm on another non-gamma stem. -/
theorem six_stem_excludes_arm (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a : LowArm G x y) (ha : φ.colour a.stem ≠ γ)
    {s : V} (hs : G.degree s = 6)
    (e : (FanRoot G x y).Adj y s) (he : φ.colour e ≠ γ) : False := by
  classical
  have hla := a.colour_leg hc hxy hx hy φ γ hpx hpy ha
  have hcard := a.slot_card φ hxy
  have hsome : ∃ m ∈ a.slots φ, m ≠ φ.colour e := by
    by_contra h
    have hsub : a.slots φ ⊆ {φ.colour e} := by
      intro m hm
      have hme : m = φ.colour e := by
        by_contra hn
        exact h ⟨m,hm,hn⟩
      simpa using hme
    have hb := card_le_card hsub
    simp only [card_singleton] at hb
    omega
  obtain ⟨m,hm,hme⟩ := hsome
  obtain ⟨hmc,hzm⟩ := (a.slot_mem φ m).1 hm
  have hmg : m ≠ γ := fun heq => hzm a.leg (hla.trans heq.symm)
  have hsg := AuditTight.six_stem_missing hc hxy hx hy hs φ γ hpx hpy e he
  have hsx : s ≠ x := by intro h; subst s; omega
  have hsy : s ≠ y := e.ne.symm
  have hsz : s ≠ a.z := by intro h; have hd := a.hz; rw [← h] at hd; omega
  have hsm : ¬ φ.Missing s m := by
    intro hm'
    have h := φ.degree_add_fanMissing hxy s
    simp only [hs,hsx,hsy,or_self,ite_false,Nat.add_zero] at h
    have hsub : ({m,γ} : Finset (Fin 7)) ⊆ φ.retainedMissing univ s := by
      intro c hc'
      simp only [mem_insert,mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · simp [retainedMissing,hm']
      · simp [retainedMissing,hsg]
    have hh := card_le_card hsub
    simp [hmg] at hh
    omega
  obtain ⟨r,hr,hmr,hgr,hrz,hrs⟩ :
      ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ ∧
        r ≠ a.z ∧ r ≠ s := by
    rcases root_coverage hc hxy hx hy φ γ hpx hpy m hmg with h | h
    · exact ⟨x,.inl rfl,h,hpx,a.hxz,hsx.symm⟩
    · exact ⟨y,.inr rfl,h,hpy,a.hyz,hsy.symm⟩
  have la := AuditTight.remote_low_arm_link hc hxy hx hy a.hz
    a.hxw a.hxz a.hyz φ γ m hpx hpy a.stem ha hmc.symm a.leg hzm hr hmr
  have ls := AuditTight.six_stem_link hc hxy hx hy hs φ γ m hpx hpy e he hme.symm hr hmr
  exact φ.three_kempe_ends_separate hrz hrs hsz.symm
    (endpoint' φ hmr hgr) (endpoint' φ hzm (fun h => h a.leg hla))
    (endpoint_rev φ hsm hsg) la.symm ls.symm



/-- The two low legs of a remote retained full support are excluded
by the new multi-low gate. A nonreceiver therefore has a unique
remote low endpoint, of degree at most four. -/
theorem nonreceiver_retained_arm (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    {w : V} (hw : G.degree w = 7) (eyw : G.Adj y w) (hwx : w ≠ x)
    (hnx : ¬ G.Adj x w)
    (hnZ : w ∉ AuditSpecial.ActualClean G) (hnP : w ∉ AuditSpecial.ActualFiveReceivers G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ≠ γ) :
    ∃ a : LowArm G x y, a.w = w ∧ lowHits G w = {a.z} := by
  classical
  have hL : (lowHits G w).card ≠ 0 := fun h => hnZ (mem_filter.mpr ⟨mem_univ _,hw,h⟩)
  obtain ⟨z,hzL⟩ := card_ne_zero.mp hL
  obtain ⟨ewz,hz⟩ := (mem_lowHits G w z).1 hzL
  have hxz : x ≠ z := fun h => hnx (h ▸ ewz.symm)
  have hyz : y ≠ z := by intro h; rw [← h,hy] at hz; omega
  have g := fanRoot_adj_of_ne ewz.symm hxz.symm hyz.symm
  have hsingle : lowHits G w = {z} := by
    ext t
    rw [mem_singleton]
    constructor
    · intro htL
      by_contra htz
      obtain ⟨ewt,ht⟩ := (mem_lowHits G w t).1 htL
      have hxt : x ≠ t := fun h => hnx (h ▸ ewt.symm)
      have hyt : y ≠ t := by intro h; rw [← h,hy] at ht; omega
      have j := fanRoot_adj_of_ne ewt.symm hxt.symm hyt.symm
      exact no_two_low_legs_on_retained_stem hc hxy hx hy hz ht hwx.symm hxz hyz hxt hyt (fun h => htz h.symm)
        φ γ hpx hpy f hf g j
    · intro h
      subst t
      exact hzL
  have hz4 : G.degree z ≤ 4 := by
    by_contra hn
    exact hnP (mem_filter.mpr ⟨mem_univ _,hw,z,by omega,hsingle⟩)
  exact ⟨⟨w,z,hwx.symm,hxz,hyz,hz4,f,g⟩,rfl,hsingle⟩

end Main7A2.AuditReceiver.General
#print axioms Main7A2.AuditReceiver.General.arm_slots_disjoint
#print axioms Main7A2.AuditReceiver.General.six_stem_excludes_arm
#print axioms Main7A2.AuditReceiver.General.nonreceiver_retained_arm
