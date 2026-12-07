import Main7A2.AuditRemoteLowLink
import Main7A2.AuditSixStemLink

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditReceiver

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

/-- In one actual cubic-full root table every colour other than the
shared colour is missing at exactly one root. -/
theorem root_coverage (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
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
  change 3 + A.card = 8 at ha
  change 7 + B.card = 8 at hb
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
structure Arm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  w : V
  z : V
  hxw : x ≠ w
  hxz : x ≠ z
  hyz : y ≠ z
  hz : G.degree z = 3
  stem : (FanRoot G x y).Adj y w
  leg : (FanRoot G x y).Adj z w

def Arm.slots (a : Arm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    Finset (Fin 7) := (φ.retainedMissing univ a.z).erase (φ.colour a.stem)

theorem Arm.slot_mem (a : Arm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (m : Fin 7) : m ∈ a.slots φ ↔ m ≠ φ.colour a.stem ∧ φ.Missing a.z m := by
  simp [Arm.slots,retainedMissing]

theorem Arm.slot_card (a : Arm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hxy : G.Adj x y) : 3 ≤ (a.slots φ).card := by
  classical
  have h := φ.degree_add_fanMissing hxy a.z
  simp only [a.hz,a.hxz.symm,a.hyz.symm,or_self,ite_false,Nat.add_zero] at h
  unfold Arm.slots
  by_cases hm : φ.colour a.stem ∈ φ.retainedMissing univ a.z
  · rw [card_erase_of_mem hm]; omega
  · rw [erase_eq_of_notMem hm]; omega

theorem Arm.colour_leg (a : Arm G x y) (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (he : φ.colour a.stem ≠ γ) : φ.colour a.leg = γ :=
  AuditTight.remote_low_arm_colour hc hxy hx hy (by rw [a.hz]; decide)
    a.hxw a.hxz a.hyz φ γ hpx hpy a.stem he a.leg

theorem Arm.slots_subset (a : Arm G x y) (φ : ProperEdgeColouring (FanRoot G x y) 7)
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
    (a b : Arm G x y) (hab : a.w ≠ b.w)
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
  have la := AuditTight.remote_low_arm_link hc hxy hx hy (by rw [a.hz]; decide)
    a.hxw a.hxz a.hyz φ γ m hpx hpy a.stem ha hca.symm a.leg hza hr hmr
  have lb := AuditTight.remote_low_arm_link hc hxy hx hy (by rw [b.hz]; decide)
    b.hxw b.hxz b.hyz φ γ m hpx hpy b.stem hb hcb.symm b.leg hzb hr hmr
  have ea := endpoint φ hza (fun h => h a.leg hla)
  have eb := endpoint φ hzb (fun h => h b.leg hlb)
  have er := endpoint φ hmr hgr
  exact φ.three_kempe_ends_separate hra hrb hz er ea eb la.symm lb.symm

/-- The two physical remote supports exhaust the six root-link colours.
In particular both stem colours are missing at their own low endpoints
and used as links by the opposite endpoint. -/
theorem two_arm_saturation (hc : SevenCritical G)
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 7)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7)
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (a b : Arm G x y) (hab : a.w ≠ b.w)
    (ha : φ.colour a.stem ≠ γ) (hb : φ.colour b.stem ≠ γ) :
    (a.slots φ).card = 3 ∧ (b.slots φ).card = 3 ∧
    φ.Missing a.z (φ.colour a.stem) ∧ φ.Missing b.z (φ.colour b.stem) ∧
    φ.colour a.stem ∈ b.slots φ ∧ φ.colour b.stem ∈ a.slots φ := by
  classical
  let A := a.slots φ
  let B := b.slots φ
  let U := (univ : Finset (Fin 7)).erase γ
  have hU : U.card = 6 := by simp [U]
  have hA : A ⊆ U := a.slots_subset φ γ (a.colour_leg hc hxy hx hy φ γ hpx hpy ha)
  have hB : B ⊆ U := b.slots_subset φ γ (b.colour_leg hc hxy hx hy φ γ hpx hpy hb)
  have hd : Disjoint A B := arm_slots_disjoint hc hxy hx hy φ γ hpx hpy a b hab ha hb
  have hs : A ∪ B ⊆ U := Finset.union_subset hA hB
  have hcard := Finset.card_le_card hs
  rw [card_union_of_disjoint hd,hU] at hcard
  have hca : 3 ≤ A.card := a.slot_card φ hxy
  have hcb : 3 ≤ B.card := b.slot_card φ hxy
  have hca' : A.card = 3 := by omega
  have hcb' : B.card = 3 := by omega
  have he : A ∪ B = U := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [card_union_of_disjoint hd,hU,hca',hcb']
  have hmiss (d : Arm G x y) (hd : (d.slots φ).card = 3) :
      φ.Missing d.z (φ.colour d.stem) := by
    by_contra hn
    have hmem : φ.colour d.stem ∉ φ.retainedMissing univ d.z := by
      simpa [retainedMissing] using hn
    unfold Arm.slots at hd
    rw [erase_eq_of_notMem hmem] at hd
    have h := φ.degree_add_fanMissing hxy d.z
    simp only [d.hz,d.hxz.symm,d.hyz.symm,or_self,ite_false,Nat.add_zero] at h
    omega
  have h1 : φ.colour a.stem ∈ A ∪ B := by rw [he]; simp [U,ha]
  have h2 : φ.colour b.stem ∈ A ∪ B := by rw [he]; simp [U,hb]
  exact ⟨hca',hcb',hmiss a hca',hmiss b hcb',
    (mem_union.mp h1).resolve_left (fun h => ((a.slot_mem φ _).1 h).1 rfl),
    (mem_union.mp h2).resolve_right (fun h => ((b.slot_mem φ _).1 h).1 rfl)⟩

end Main7A2.AuditReceiver

#print axioms Main7A2.AuditReceiver.root_coverage
#print axioms Main7A2.AuditReceiver.Arm.slot_mem
#print axioms Main7A2.AuditReceiver.Arm.slot_card
#print axioms Main7A2.AuditReceiver.Arm.colour_leg
#print axioms Main7A2.AuditReceiver.Arm.slots_subset
#print axioms Main7A2.AuditReceiver.arm_slots_disjoint
#print axioms Main7A2.AuditReceiver.two_arm_saturation
