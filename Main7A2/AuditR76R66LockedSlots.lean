import Main7A2.AuditR75R66RigidSixCapacity
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
open AuditReceiver AuditTight NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- R66 D.3: universal locking is a property of a fixed physical
edge in every genuine root table, not a restriction on the orbit. -/
structure LockedRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y s : V) where
  root : G.Adj x y
  dx : G.degree x = 3
  dy : G.degree y = 7
  sx : s ≠ x
  stem : (FanRoot G x y).Adj y s
  locked : ∀ (φ : ProperEdgeColouring (FanRoot G x y) 7) (γ : Fin 7),
    ¬ φ.Missing x γ → ¬ φ.Missing y γ → φ.colour stem = γ

/-- Witness of a target in D.3. The intermediate vertex and both
edges are kept fixed across all complete exchanges. -/
structure LockedRemote (G : SimpleGraph V) [DecidableRel G.Adj] (x y s z : V) where
  p : V
  px : p ≠ x
  ps : p ≠ s
  zx : z ≠ x
  zy : z ≠ y
  zs : z ≠ s
  dz : G.degree z ≤ 5
  stem : (FanRoot G x y).Adj y p
  leg : (FanRoot G x y).Adj z p

/-- An actual opposite endpoint of a root path, encoded by its
physical vertex and colour. -/
def RootSlot (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (z : V) (m : Fin 7) : Prop :=
  m ≠ γ ∧
    ((φ.Missing z m ∧ ¬ φ.Missing z γ) ∨
      (¬ φ.Missing z m ∧ φ.Missing z γ)) ∧
    ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧
      (φ.twoColour m γ).Reachable z r

def rootSlots (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (z : V) : Finset (Fin 7) :=
  univ.filter (RootSlot φ γ z)

theorem mem_rootSlots (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (z : V) (m : Fin 7) :
    m ∈ rootSlots φ γ z ↔ RootSlot φ γ z m := by
  simp [rootSlots]

namespace LockedRoot
variable {x y s : V} (R : LockedRoot G x y s)
include R

theorem sy : s ≠ y := R.stem.ne.symm

theorem covered (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ) (hm : m ≠ γ) :
    ∃ r : V, (r = x ∨ r = y) ∧ φ.Missing r m ∧ ¬ φ.Missing r γ := by
  rcases root_coverage hc R.root R.dx R.dy φ γ hpx hpy m hm with h | h
  · exact ⟨x,.inl rfl,h,hpx⟩
  · exact ⟨y,.inr rfl,h,hpy⟩

/-- A swap from a nonlinked endpoint preserves the common root colour
and must avoid the full root, by universal physical locking. -/
theorem separated_swap (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7} {z : V}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hm : m ≠ γ)
    (hz : (φ.Missing z m ∧ ¬ φ.Missing z γ) ∨
      (¬ φ.Missing z m ∧ φ.Missing z γ))
    (hn : ¬ RootSlot φ γ z m) :
    ¬ (φ.kempeSwap m γ z).Missing x γ ∧
    ¬ (φ.kempeSwap m γ z).Missing y γ ∧
    ¬ (φ.twoColour m γ).Reachable z y := by
  classical
  have sep (r : V) (hr : r = x ∨ r = y) (hmr : φ.Missing r m) :
      ¬ (φ.twoColour m γ).Reachable z r :=
    fun h => hn ⟨hm,hz,r,hr,hmr,h⟩
  have keep (r : V) (hr : r = x ∨ r = y) (hp : ¬ φ.Missing r γ) :
      ¬ (φ.kempeSwap m γ z).Missing r γ := by
    intro h
    by_cases hl : (φ.twoColour m γ).Reachable z r
    · have hh := (φ.missing_kempeSwap m γ γ z r hl).1 h
      rw [Equiv.swap_apply_right] at hh
      exact sep r hr hh hl
    · exact hp ((φ.missing_kempeSwap_of_not_reachable m γ γ z r hl).1 h)
  have hx' := keep x (.inl rfl) hpx
  have hy' := keep y (.inr rfl) hpy
  refine ⟨hx',hy',?_⟩
  intro hl
  have he := φ.kempeSwap_colour_of_reachable m γ R.stem hl
  rw [R.locked φ γ hpx hpy,Equiv.swap_apply_right] at he
  exact hm (he.symm.trans (R.locked _ γ hx' hy'))

/-- All vacancies of the locked tip itself are paid by root slots. -/
theorem tip_missing_link (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hm : φ.Missing s m) : RootSlot φ γ s m := by
  classical
  have hsg : ¬ φ.Missing s γ := fun h =>
    h R.stem.symm ((φ.symmetric R.stem.symm).trans (R.locked φ γ hpx hpy))
  by_contra hn
  have hmg : m ≠ γ := fun h => hsg (h ▸ hm)
  obtain ⟨_,_,hsep⟩ := R.separated_swap hc φ hpx hpy hmg (.inl ⟨hm,hsg⟩) hn
  exact hsep (show (φ.twoColour m γ).Adj s y from
    ⟨R.stem.symm,.inr ((φ.symmetric R.stem.symm).trans (R.locked φ γ hpx hpy))⟩).reachable

theorem remote_stem_ne (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {γ : Fin 7} (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z : V} (A : LockedRemote G x y s z) : φ.colour A.stem ≠ γ :=
  fun h => φ.proper A.stem R.stem A.ps (h.trans (R.locked φ γ hpx hpy).symm)

/-- Every low target of degree at most four presents the common colour. -/
theorem low_present (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z : V} (A : LockedRemote G x y s z) (hz : G.degree z ≤ 4) :
    ¬ φ.Missing z γ := by
  intro h
  exact h A.leg (remote_low_arm_colour hc R.root R.dx R.dy hz
    A.px.symm A.zx.symm A.zy.symm φ γ hpx hpy A.stem
    (R.remote_stem_ne φ hpx hpy A) A.leg)

/-- A nonlinked vacancy at a gamma-present target creates a gamma
vacancy in a new genuine root table. -/
theorem create_vacancy (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7} {z : V}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    (hzg : ¬ φ.Missing z γ) (hzm : φ.Missing z m)
    (hn : ¬ RootSlot φ γ z m) :
    ¬ (φ.kempeSwap m γ z).Missing x γ ∧
    ¬ (φ.kempeSwap m γ z).Missing y γ ∧
    (φ.kempeSwap m γ z).Missing z γ := by
  have hm : m ≠ γ := fun e => hzg (e ▸ hzm)
  obtain ⟨hx',hy',_⟩ := R.separated_swap hc φ hpx hpy hm (.inl ⟨hzm,hzg⟩) hn
  exact ⟨hx',hy',(φ.missing_kempeSwap m γ γ z z SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_right]; exact hzm)⟩

theorem low_missing_link (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z : V} (A : LockedRemote G x y s z) (hz : G.degree z ≤ 4)
    (hzm : φ.Missing z m) : RootSlot φ γ z m := by
  classical
  by_contra hn
  obtain ⟨hx',hy',hz'⟩ := R.create_vacancy hc φ hpx hpy
    (R.low_present hc φ hpx hpy A hz) hzm hn
  exact R.low_present hc _ hx' hy' A hz hz'

/-- A gamma-vacant target uses at least four slots: its five present
colours except its actual arm colour. The stem is protected by locking,
even when its colour belongs to the exchanged pair. -/
theorem vacant_present_link (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ m : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z : V} (A : LockedRemote G x y s z) (hzg : φ.Missing z γ)
    (hzm : ¬ φ.Missing z m) (hml : m ≠ φ.colour A.leg) :
    RootSlot φ γ z m := by
  classical
  by_contra hn
  have hmg : m ≠ γ := fun e => hzm (e ▸ hzg)
  obtain ⟨hx',hy',hysep⟩ := R.separated_swap hc φ hpx hpy hmg (.inr ⟨hzm,hzg⟩) hn
  let ψ := φ.kempeSwap m γ z
  have hzg' : ¬ ψ.Missing z γ := by
    intro h
    have hh := (φ.missing_kempeSwap m γ γ z z SimpleGraph.Reachable.rfl).1 h
    rw [Equiv.swap_apply_right] at hh
    exact hzm hh
  have hleg : ψ.colour A.leg = φ.colour A.leg := by
    rw [φ.kempeSwap_colour_of_reachable m γ A.leg SimpleGraph.Reachable.rfl]
    exact Equiv.swap_apply_of_ne_of_ne hml.symm (fun h => hzg A.leg h)
  exact hzg A.leg (hleg.symm.trans
    (remote_present_arm_colour_le_five hc R.root R.dx R.dy A.dz
      A.px.symm A.zx.symm A.zy.symm ψ γ hx' hy' A.stem
      (R.remote_stem_ne ψ hx' hy' A) A.leg hzg'))

theorem vacant_slots_four (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {γ : Fin 7}
    (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z : V} (A : LockedRemote G x y s z) (hzg : φ.Missing z γ) :
    4 ≤ (rootSlots φ γ z).card := by
  classical
  have hz5 : G.degree z = 5 := by
    by_contra h
    exact R.low_present hc φ hpx hpy A (by have := A.dz; omega) hzg
  let P := (univ : Finset (Fin 7)) \ φ.retainedMissing univ z
  have hd := φ.degree_add_fanMissing R.root z
  simp only [A.zx,A.zy,or_self,ite_false,Nat.add_zero,hz5] at hd
  have hP : P.card = 5 := by
    dsimp [P]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have hleg : φ.colour A.leg ∈ P := by
    simp [P,retainedMissing]
    intro h
    exact h A.leg rfl
  have hsub : P.erase (φ.colour A.leg) ⊆ rootSlots φ γ z := by
    intro m hm
    obtain ⟨hne,hmP⟩ := mem_erase.mp hm
    have hmp : ¬ φ.Missing z m := by simpa [P,retainedMissing] using hmP
    exact (mem_rootSlots φ γ z m).2 (R.vacant_present_link hc φ hpx hpy A hzg hmp hne)
  have h := card_le_card hsub
  rw [card_erase_of_mem hleg,hP] at h
  omega

end LockedRoot

/-- Distinct nonroot endpoints cannot use a common root slot. -/
theorem rootSlots_disjoint {x y : V}
    (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {γ : Fin 7} (hpx : ¬ φ.Missing x γ) (hpy : ¬ φ.Missing y γ)
    {z t : V} (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hzt : z ≠ t) : Disjoint (rootSlots φ γ z) (rootSlots φ γ t) := by
  classical
  apply disjoint_left.mpr
  intro m hm hn
  obtain ⟨_,hz,r,hr,hmr,hl⟩ := (mem_rootSlots φ γ z m).1 hm
  obtain ⟨_,ht,q,hq,hmq,hqL⟩ := (mem_rootSlots φ γ t m).1 hn
  have heq : q = r := by
    rcases hr with rfl | rfl <;> rcases hq with rfl | rfl
    · rfl
    · exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmr hmq⟩)
    · exact False.elim (hc.no_seven_colour ⟨φ.restoreEdge m hmq hmr⟩)
    · rfl
  subst q
  have hrz : r ≠ z := by rcases hr with rfl | rfl; exact hzx.symm; exact hzy.symm
  have hrt : r ≠ t := by rcases hr with rfl | rfl; exact htx.symm; exact hty.symm
  have hrg : ¬ φ.Missing r γ := by rcases hr with rfl | rfl <;> assumption
  have endp (v : V) (hv : (φ.Missing v m ∧ ¬ φ.Missing v γ) ∨
      (¬ φ.Missing v m ∧ φ.Missing v γ)) : ∃! w, (φ.twoColour m γ).Adj v w := by
    rcases hv with h | h
    · exact endpoint_of_missing_present φ h.1 h.2
    · exact endpoint_of_present_missing φ h.1 h.2
  exact φ.three_kempe_ends_separate hrz hrt hzt
    (endpoint_of_missing_present φ hmr hrg) (endp z hz) (endp t ht) hl.symm hqL.symm

theorem rootSlots_subset {x y : V} (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (γ : Fin 7) (z : V) : rootSlots φ γ z ⊆ (univ : Finset (Fin 7)).erase γ := by
  intro m hm
  exact mem_erase.mpr ⟨((mem_rootSlots φ γ z m).1 hm).1,mem_univ _⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.LockedRoot.separated_swap
#print axioms Main7A2.AuditSpecial.LockedRoot.tip_missing_link
#print axioms Main7A2.AuditSpecial.LockedRoot.low_missing_link
#print axioms Main7A2.AuditSpecial.LockedRoot.vacant_slots_four
#print axioms Main7A2.AuditSpecial.rootSlots_disjoint
