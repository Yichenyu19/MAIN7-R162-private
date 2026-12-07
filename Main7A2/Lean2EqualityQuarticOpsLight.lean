import Main7A2.Lean2EqualityCubicShaveLight
import Main7A2.AuditGeneralPalette
import Main7A2.NearOrbitPhysicalSlots
import Main7A2.AdjacentTriangle
import Main7A2.TightRootFullPath

/-! Dependency-light reuse of existing generic physical operations:
R26CCutVacancies, AuditQuarticPivot (pair inequality only),
R46CRetainedArmGeneric, R46CGenericPivot (separation, recolour, swap).
No changed mathematics or old-file edits. -/

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean2Equality.Physical
open Main7A2.AuditGeneralPalette
section Cut
variable {V : Type*} {G P H : SimpleGraph V} {k : ℕ}
/-- Restricting away a known coloured edge frees its exact physical colour
at both ends, by properness, not by assuming an independent colour table. -/
theorem missing_of_restrict_cut (φ : ProperEdgeColouring P k)
    (hHP : H ≤ P) {v w : V} (e : P.Adj v w) (hn : ¬ H.Adj v w) :
    (φ.restrict hHP).Missing v (φ.colour e) := by
  intro z f he
  have hzw : z ≠ w := fun h => hn (h ▸ f)
  exact φ.proper (hHP f) e hzw he

/-- Restoring an edge leaves every vacancy at a physical nonendpoint. -/
theorem restoreEdge_missing_away {v a b : V}
    (φ : ProperEdgeColouring (FanRoot P a b) k) (c q : Fin k)
    (ha : φ.Missing a c) (hb : φ.Missing b c)
    (hva : v ≠ a) (hvb : v ≠ b) (hq : φ.Missing v q) :
    (φ.restoreEdge c ha hb).Missing v q := by
  intro w e he
  let f := fanRoot_adj_of_ne e hva hvb
  exact hq f ((φ.restoreEdge_colour_on_retained c ha hb f).symm.trans he)

theorem missing_swap_fixed_colour (φ : ProperEdgeColouring P k)
    (a b c : Fin k) (r v : V) (hca : c ≠ a) (hcb : c ≠ b)
    (hm : φ.Missing v c) : (φ.kempeSwap a b r).Missing v c := by
  by_cases hr : (φ.twoColour a b).Reachable r v
  · apply (φ.missing_kempeSwap a b c r v hr).2
    rwa [Equiv.swap_apply_of_ne_of_ne hca hcb]
  · exact (φ.missing_kempeSwap_of_not_reachable a b c r v hr).2 hm


end Cut

section Pair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem quartic_pair_ne {u v w z : V} (huw : u ≠ w) (huz : u ≠ z) :
    s(u,v) ≠ s(w,z) := by
  intro h
  rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (w,z))).mp h with h | h
  · exact huw (congrArg Prod.fst h)
  · exact huz (congrArg Prod.fst h)


end Pair

section Arm
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
/-- In the projection retaining the entire deficit union, a two-edge
retained arm from a nonfull centre cannot end at a retained vacancy.
This works for an arbitrary number of common colours. -/
theorem r46c_retained_arm_missing_subset (hG : ¬ HasKColouring G k)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x ≤ k)
    (hy : G.degree y < k) (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ)
    {p : Fin k} (hp : φ.Missing z p) : p ∈ commonPresent φ := by
  classical
  by_contra hn
  let K := univ \ commonPresent φ
  let H := φ.rootedRetention K
  have hfw : H.Adj y w := .inl ⟨f,mem_sdiff.mpr ⟨mem_univ _,hf⟩⟩
  have hgz : H.Adj w z := .inl ⟨g,mem_sdiff.mpr ⟨mem_univ _,hg⟩⟩
  obtain ⟨F,hFH,hF,hroot,hsum,ex,ey,hcap,sy,fy⟩ :=
    common_palette_tight_kernel hG e φ hx (by omega)
  have hwF := fy w hfw hxw.symm
  change F.degree w = K.card at hwF
  have hwH : H.degree w = K.card := by
    have hle : F.degree w ≤ H.degree w := SimpleGraph.degree_le_of_le hFH
    have hh := hcap w
    change H.degree w ≤ K.card at hh
    omega
  have gF := AuditTight.star_of_degree_eq hFH (hwF.trans hwH.symm) hgz
  have hdy := φ.degree_rootedRetention_add_missing K e y
  rw [common_palette_retained_missing φ y (.inr rfl)] at hdy
  have hny := φ.degree_add_fanMissing e y
  simp only [or_true,ite_true] at hdy hny
  change H.degree y + (φ.retainedMissing univ y).card = K.card + 1 at hdy
  change F.degree y = H.degree y at ey
  have hyF : F.degree y < K.card := by omega
  obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
  have hzF := tight_path_full_of_second_nonfull hF.uncolourable hroot
    (by exact hsum) hyF hxw hxz hyz (sy w hfw) gF.symm ψ
  change F.degree z = K.card at hzF
  have hle : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  have hcount := φ.degree_rootedRetention_add_missing K e z
  simp only [hxz.symm,hyz.symm,or_self,ite_false,Nat.add_zero] at hcount
  change H.degree z + (φ.retainedMissing K z).card = K.card at hcount
  have hm : p ∈ φ.retainedMissing K z :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,hp⟩
  have hp' := card_pos.mpr (show (φ.retainedMissing K z).Nonempty from ⟨p,hm⟩)
  omega


end Arm

section Pivot
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G P : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
theorem r46c_generic_exterior_separation (hG : ¬ HasKColouring G k)
    {x y z : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hzx : z ≠ x) (hzy : z ≠ y)
    {m p : Fin k} (hm : φ.Missing x m) (hp : φ.Missing y p)
    (hz : φ.Missing z m ∨ φ.Missing z p) :
    ¬ (φ.twoColour m p).Reachable z x ∧
    ¬ (φ.twoColour m p).Reachable z y := by
  classical
  have hmp := φ.reachable_missing_of_uncolourable hG m p hm hp
  have hxm : ¬ φ.Missing x p := fun h => hG ⟨φ.restoreEdge p h hp⟩
  have hyp : ¬ φ.Missing y m := fun h => hG ⟨φ.restoreEdge m hm h⟩
  have hsep : ¬ (φ.twoColour m p).Reachable z x := by
    intro hr
    by_cases hzm : φ.Missing z m
    · by_cases hzp : φ.Missing z p
      · exact hzx (NearOrbit.isolated_of_two_missing φ hzm hzp hr).symm
      · exact φ.three_kempe_ends_separate e.ne hzx.symm hzy.symm
          (NearOrbit.endpoint_of_missing_present φ hm hxm)
          (NearOrbit.endpoint_of_present_missing φ hyp hp)
          (NearOrbit.endpoint_of_missing_present φ hzm hzp) hmp hr.symm
    · have hzp := hz.resolve_left hzm
      exact φ.three_kempe_ends_separate e.ne hzx.symm hzy.symm
        (NearOrbit.endpoint_of_missing_present φ hm hxm)
        (NearOrbit.endpoint_of_present_missing φ hyp hp)
        (NearOrbit.endpoint_of_present_missing φ hzm hzp) hmp hr.symm
  exact ⟨hsep,fun h => hsep (h.trans hmp.symm)⟩

omit [Fintype V] [DecidableEq V] in
/-- A single actual edge is recoloured, preserving every other
physical edge and all vacancies except the new colour at its ends. -/
theorem r46c_generic_recolour (φ : ProperEdgeColouring P k)
    {v w : V} (e : P.Adj v w) {a : Fin k}
    (hv : φ.Missing v a) (hw : φ.Missing w a) :
    ∃ ψ : ProperEdgeColouring P k,
      ψ.colour e = a ∧
      (∀ {r s : V} (f : P.Adj r s), s(r,s) ≠ s(v,w) → ψ.colour f = φ.colour f) ∧
      (∀ {r : V} {p : Fin k}, (p ≠ a ∨ (r ≠ v ∧ r ≠ w)) →
        φ.Missing r p → ψ.Missing r p) ∧
      ψ.Missing v (φ.colour e) ∧ ψ.Missing w (φ.colour e) := by
  classical
  let Q := FanRoot P v w
  have hQP : Q ≤ P := fun _ _ h => (fanRoot_adj_iff.mp h).1
  let ρ := φ.restrict hQP
  have hv' : ρ.Missing v a := fun _ h => hv (hQP h)
  have hw' : ρ.Missing w a := fun _ h => hw (hQP h)
  let ψ := ρ.restoreEdge a hv' hw'
  refine ⟨ψ,ρ.restoreEdge_colour_on_root a hv' hw' e,?_,?_,?_,?_⟩
  · intro r s f hn
    exact ρ.restoreEdge_colour_on_retained a hv' hw' (fanRoot_adj_iff.mpr ⟨f,hn⟩)
  · intro r p h hp
    rcases h with h | ⟨hrv,hrw⟩
    · exact restoreEdge_missing_other ρ a p hv' hw' (fun _ f => hp (hQP f)) h.symm
    · exact restoreEdge_missing_away ρ a p hv' hw' hrv hrw (fun _ f => hp (hQP f))
  · exact restoreEdge_missing_other ρ a (φ.colour e) hv' hw'
      (missing_of_restrict_cut φ hQP e (fun h => (fanRoot_adj_iff.mp h).2 rfl))
      (fun h => hv e h.symm)
  · have h : ρ.Missing w (φ.colour e) := by
      have h' := missing_of_restrict_cut φ hQP e.symm
        (fun h => (fanRoot_adj_iff.mp h.symm).2 rfl)
      exact fun _ f hf => h' f (hf.trans (φ.symmetric e.symm).symm)
    exact restoreEdge_missing_other ρ a (φ.colour e) hv' hw' h (fun h => hv e h.symm)

/-- A root-avoiding exchange makes a prescribed outside vacancy
at an exterior point and keeps the entire centre star. -/
theorem r46c_generic_exterior_swap (hG : ¬ HasKColouring G k)
    {x y z : V} (e : G.Adj x y) (hzx : z ≠ x) (hzy : z ≠ y)
    (φ : ProperEdgeColouring (FanRoot G x y) k) {m p : Fin k}
    (hm : φ.Missing x m) (hp : φ.Missing y p)
    (hz : φ.Missing z m ∨ φ.Missing z p) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) k,
      (∀ a, ψ.Missing x a ↔ φ.Missing x a) ∧
      (∀ a, ψ.Missing y a ↔ φ.Missing y a) ∧
      (∀ {v : V} (f : (FanRoot G x y).Adj y v), ψ.colour f = φ.colour f) ∧
      (∀ {v w : V} (f : (FanRoot G x y).Adj v w),
        φ.colour f ≠ m → φ.colour f ≠ p → ψ.colour f = φ.colour f) ∧
      (∀ {v : V} {a : Fin k}, a ≠ m → a ≠ p → φ.Missing v a → ψ.Missing v a) ∧
      (ψ.Missing z m ↔ φ.Missing z p) ∧
      (ψ.Missing z p ↔ φ.Missing z m) := by
  classical
  obtain ⟨hx,hy⟩ := r46c_generic_exterior_separation hG e φ hzx hzy hm hp hz
  let ψ := φ.kempeSwap m p z
  refine ⟨ψ,fun a => φ.missing_kempeSwap_of_not_reachable m p a z x hx,
    fun a => φ.missing_kempeSwap_of_not_reachable m p a z y hy,
    fun f => φ.kempeSwap_colour_of_not_reachable m p f hy,?_,?_,?_,?_⟩
  · intro v w f ha hb
    by_cases hr : (φ.twoColour m p).Reachable z v
    · rw [φ.kempeSwap_colour_of_reachable m p f hr,Equiv.swap_apply_of_ne_of_ne ha hb]
    · exact φ.kempeSwap_colour_of_not_reachable m p f hr
  · intro v a ha hb h
    exact missing_swap_fixed_colour φ m p a z v ha hb h
  · rw [φ.missing_kempeSwap m p m z z SimpleGraph.Reachable.rfl,Equiv.swap_apply_left]
  · rw [φ.missing_kempeSwap m p p z z SimpleGraph.Reachable.rfl,Equiv.swap_apply_right]


end Pivot
end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.r46c_retained_arm_missing_subset
#print axioms Main7A2.Lean2Equality.Physical.r46c_generic_exterior_separation
#print axioms Main7A2.Lean2Equality.Physical.r46c_generic_recolour
#print axioms Main7A2.Lean2Equality.Physical.r46c_generic_exterior_swap
