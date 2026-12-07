import Main7A2.Lean2EqualityNearOpsLight
import Main7A2.AuditGeneralNearTight

/-! Inherited R99 proof; light import and namespace only. -/

noncomputable section

-- Generalized from AuditR86NearSixFacts (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical
namespace NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

/-- Either orientation of a six-colour 4--5 near-tight root. -/
structure Root (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x ≤ 5
  dy : G.degree y ≤ 5
  sum : G.degree x + G.degree y = 9

variable (R : Root G x y)

structure Table (G : SimpleGraph V) (x y : V) where
  col : ProperEdgeColouring (FanRoot G x y) 6
  gamma : Fin 6
  px : ¬ col.Missing x gamma
  py : ¬ col.Missing y gamma

include R

theorem palette (hG : ¬ HasKColouring G 6) (T : Table G x y) {a : Fin 6}
    (ha : a ≠ T.gamma) : T.col.Missing x a ∨ T.col.Missing y a := by
  classical
  obtain ⟨c,hc⟩ := AuditGeneralPalette.near_common_unique hG R.edge
    (by exact R.sum) T.col
  have hg : T.gamma ∈ AuditGeneralPalette.commonPresent T.col :=
    mem_filter.mpr ⟨mem_univ _,T.px,T.py⟩
  rw [hc,mem_singleton] at hg
  by_contra hn
  push Not at hn
  have ha' : a ∈ AuditGeneralPalette.commonPresent T.col :=
    mem_filter.mpr ⟨mem_univ _,hn.1,hn.2⟩
  rw [hc,mem_singleton] at ha'
  exact ha (ha'.trans hg.symm)

/-- Fact 1(1), vacancy part, via the actual five-colour kernel. -/
theorem stem_missing_only (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma)
    {a : Fin 6} (hm : T.col.Missing z a) : a = T.gamma := by
  classical
  by_contra hn
  let K := (univ : Finset (Fin 6)).erase T.gamma
  let H := T.col.rootedRetention K
  have hret : H.Adj y z := .inl ⟨f,mem_erase.mpr ⟨hf,mem_univ _⟩⟩
  obtain ⟨F,hFH,hF,hroot,hdx,hdy,hcap,sy,fy⟩ :=
    AuditGeneralPalette.near_tight_kernel hG R.edge
      (by exact R.sum) (by have h := R.dx; omega) (by have h := R.dy; omega)
      T.col T.gamma T.px T.py
  have hfull := fy z hret hzx
  have hle : F.degree z ≤ H.degree z := SimpleGraph.degree_le_of_le hFH
  have hcnt := T.col.degree_rootedRetention_add_missing K R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hcnt
  have hk : K.card = 5 := by simp [K]
  rw [hk] at hcnt
  have hpos : 0 < (T.col.retainedMissing K z).card :=
    card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨hn,mem_univ _⟩,hm⟩⟩
  change H.degree z + _ = _ at hcnt
  omega

/-- Any strong arm on a noncommon stem is itself common-coloured.
This is Fact 1(2) for the low-end configurations in Lemma 2.11. -/
theorem strong_arm (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z t : V} (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (ht : G.degree t ≤ 4)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f ≠ T.gamma) : T.col.colour g = T.gamma :=
  AuditGeneralPalette.near_tight_low_arm hG R.edge (by exact R.sum)
    (by have h := R.dx; omega) (by have h := R.dy; omega) (by omega)
    hzx.symm htx.symm hty.symm T.col T.gamma T.px T.py f g hf

/-- A retained stem's sole vacancy is linked to the root missing
the other colour, except for the stem colour itself. -/
theorem stem_link (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z r : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma)
    (hz : T.col.Missing z T.gamma) {a : Fin 6}
    (ha : a ≠ T.gamma) (haf : a ≠ T.col.colour f)
    (hr : r = x ∨ r = y) (hm : T.col.Missing r a) :
    (T.col.twoColour T.gamma a).Reachable z r := by
  classical
  by_contra hn
  let ψ := T.col.kempeSwap T.gamma a z
  have hroot (v : V) (hv : v = x ∨ v = y) : ¬ ψ.Missing v T.gamma := by
    have hp : ¬ T.col.Missing v T.gamma := by rcases hv with rfl | rfl; exact T.px; exact T.py
    by_cases h : (T.col.twoColour T.gamma a).Reachable z v
    · intro hmiss
      have h' := (T.col.missing_kempeSwap T.gamma a T.gamma z v h).1 hmiss
      rw [Equiv.swap_apply_left] at h'
      have he : v = r := by
        by_contra hne
        rcases hv with rfl | rfl <;> rcases hr with rfl | rfl
        · exact hne rfl
        · exact hG ⟨T.col.restoreEdge a h' hm⟩
        · exact hG ⟨T.col.restoreEdge a hm h'⟩
        · exact hne rfl
      exact hn (he ▸ h)
    · exact fun hmiss => hp ((T.col.missing_kempeSwap_of_not_reachable T.gamma a T.gamma z v h).1 hmiss)
  let U : Table G x y := ⟨ψ,T.gamma,hroot x (.inl rfl),hroot y (.inr rfl)⟩
  have hfU : U.col.colour f = T.col.colour f := by
    change ψ.colour f = T.col.colour f
    by_cases hl : (T.col.twoColour T.gamma a).Reachable z y
    · rw [T.col.kempeSwap_colour_of_reachable _ _ f hl,Equiv.swap_apply_of_ne_of_ne hf haf.symm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ f hl
  have hmU : U.col.Missing z a :=
    (T.col.missing_kempeSwap T.gamma a a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hz)
  exact ha (stem_missing_only R hG U hzx hzy f (hfU.trans_ne hf) hmU)

end NearSixAny
end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.palette
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.stem_missing_only
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.strong_arm
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.stem_link
end

-- Generalized from AuditR86NearSixCommonLow (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- A low neighbour on the common-coloured stem can be
recoloured into a different common colour while preserving
all other centre edges and every remote old common edge.
This closes the physical recolouring in CLMZ Case 1.2. -/
theorem common_low_stem_impossible (hG : ¬ HasKColouring G 6)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (hzz0 : z ≠ z0) (h0 : G.degree z0 < 6) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t) (hf0 : T.col.colour f0 = T.gamma) : False := by
  classical
  have hf : T.col.colour f ≠ T.gamma := fun h =>
    T.col.proper f f0 hzz0 (h.trans hf0.symm)
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hcnt := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham : T.col.Missing z0 a := (mem_filter.mp ha).2
  have hag : a ≠ T.gamma := fun h =>
    ham f0.symm ((T.col.symmetric f0.symm).trans (hf0.trans h.symm))
  have ready : ∃ (U : Table G x y) (m : Fin 6),
      U.gamma = T.gamma ∧ U.col.Missing y m ∧ U.col.Missing z0 m ∧
      U.col.colour f0 = T.gamma ∧ U.col.colour f = T.col.colour f ∧
      U.col.colour g = T.gamma := by
    rcases palette R hG T hag with hax | hay
    · have hcy := T.col.degree_add_fanMissing R.edge y
      have hdy := R.dy
      simp at hcy
      obtain ⟨m,hm⟩ := card_pos.mp
        (show 0 < (T.col.retainedMissing univ y).card by omega)
      have hmy := (mem_filter.mp hm).2
      have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
      obtain ⟨ψ,hx,hy,hstar,hkeep,_,_,hz⟩ :=
        r46c_generic_exterior_swap hG R.edge hz0x hz0y T.col hax hmy (.inl ham)
      let U : Table G x y := ⟨ψ,T.gamma,
        fun h => T.px ((hx _).1 h),fun h => T.py ((hy _).1 h)⟩
      exact ⟨U,m,rfl,(hy _).2 hmy,hz.2 ham,(hstar f0).trans hf0,hstar f,
        (hkeep g (hg.trans_ne hag.symm) (hg.trans_ne hmg.symm)).trans hg⟩
    · exact ⟨T,a,rfl,hay,ham,hf0,rfl,hg⟩
  obtain ⟨U,m,hU,hmy,hmz,h0U,hfU,hgU⟩ := ready
  have hmx : ¬ U.col.Missing x m := fun h => hG ⟨U.col.restoreEdge m h hmy⟩
  have hmγ : m ≠ T.gamma := fun h => U.py (hU.symm ▸ (h ▸ hmy))
  obtain ⟨ψ,hcol,hkeep,hmiss,_,_⟩ := r46c_generic_recolour U.col f0 hmy hmz
  have hxkeep : ∀ v (e : (FanRoot G x y).Adj x v), ψ.colour e = U.col.colour e := by
    intro v e
    apply hkeep e
    intro h
    have he := Sym2.eq_iff.mp h
    rcases he with h | h
    · exact R.edge.ne h.1
    · exact hz0x h.1.symm
  have hpx : ¬ ψ.Missing x m := by
    intro h
    apply hmx
    intro v e he
    exact h e ((hxkeep v e).trans he)
  let W : Table G x y := ⟨ψ,m,hpx,fun h => h f0 hcol⟩
  have hff : ψ.colour f = U.col.colour f := by
    apply hkeep f
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact hzz0 h.2
    · exact hz0y h.1.symm
  have hgg : ψ.colour g = U.col.colour g := by
    apply hkeep g
    intro h
    rcases Sym2.eq_iff.mp h with h | h
    · exact f.ne h.1.symm
    · exact hzz0 h.1
  have hfm : W.col.colour f ≠ W.gamma := by
    change ψ.colour f ≠ m
    rw [hff]
    exact fun h => hmy f h
  have hnew := strong_arm R hG W hzx htx hty ht f g hfm
  change ψ.colour g = m at hnew
  exact hmγ (hnew.symm.trans (hgg.trans hgU))

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.common_low_stem_impossible
end

-- Generalized from AuditR86NearSixProtected (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Preserve the centre star, root palettes, all common edges
and all common vacancies under an exterior cross-root exchange. -/
def Protected (T U : Table G x y) : Prop :=
  U.gamma = T.gamma ∧
  (∀ a, U.col.Missing x a ↔ T.col.Missing x a) ∧
  (∀ a, U.col.Missing y a ↔ T.col.Missing y a) ∧
  (∀ {v : V} (f : (FanRoot G x y).Adj y v), U.col.colour f = T.col.colour f) ∧
  (∀ {v w : V} (f : (FanRoot G x y).Adj v w),
    T.col.colour f = T.gamma → U.col.colour f = T.gamma) ∧
  (∀ v, T.col.Missing v T.gamma → U.col.Missing v T.gamma)

omit R in
theorem protected_refl (T : Table G x y) : Protected T T :=
  ⟨rfl,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ => rfl,fun _ h => h,fun _ h => h⟩

omit R in
theorem protected_trans {T U W : Table G x y} (h : Protected T U) (h' : Protected U W) :
    Protected T W := by
  refine ⟨h'.1.trans h.1,fun a => (h'.2.1 a).trans (h.2.1 a),
    fun a => (h'.2.2.1 a).trans (h.2.2.1 a),
    fun f => (h'.2.2.2.1 f).trans (h.2.2.2.1 f),?_,?_⟩
  · intro v w f hf
    exact (h'.2.2.2.2.1 f ((h.2.2.2.2.1 f hf).trans h.1.symm)).trans h.1
  · intro v hv
    exact h.1 ▸ h'.2.2.2.2.2 v (h.1.symm ▸ h.2.2.2.2.2 v hv)

theorem centre_vacancy (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) {a : Fin 6}
    (ha : a ≠ T.gamma) (ham : T.col.Missing t a) :
    ∃ (U : Table G x y) (m : Fin 6), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  rcases palette R hG T ha with hax | hay
  · have hcy := T.col.degree_add_fanMissing R.edge y
    have hdy := R.dy
    simp at hcy
    obtain ⟨m,hm⟩ := card_pos.mp
      (show 0 < (T.col.retainedMissing univ y).card by omega)
    have hmy := (mem_filter.mp hm).2
    have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
    obtain ⟨ψ,hx,hy,hstar,hkeep,hmiss,_,hz⟩ :=
      r46c_generic_exterior_swap hG R.edge htx hty T.col hax hmy (.inl ham)
    let U : Table G x y := ⟨ψ,T.gamma,fun h => T.px ((hx _).1 h),
      fun h => T.py ((hy _).1 h)⟩
    refine ⟨U,m,⟨rfl,hx,hy,hstar,?_,?_⟩,(hy _).2 hmy,hz.2 ham⟩
    · intro v w f hf
      exact (hkeep f (hf.trans_ne ha.symm) (hf.trans_ne hmg.symm)).trans hf
    · intro v hv
      exact hmiss ha.symm hmg.symm hv
  · exact ⟨T,a,protected_refl T,hay,ham⟩

/-- A remote low vertex presenting the common colour can always
be made to miss a centre-missing colour, preserving the common
colour and the physical centre star. -/
theorem centre_vacancy_low (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 4) :
    ∃ (U : Table G x y) (m : Fin 6), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m := by
  classical
  have hcnt := T.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.gamma}:Finset (Fin 6)).card < (T.col.retainedMissing univ t).card by simp; omega)
  exact centre_vacancy R hG T htx hty (fun h => han (by simp [h])) (mem_filter.mp ha).2

/-- The protected common/centre-colour exchange from a remote
endpoint avoids a nonfull retained stem and the centre. -/
theorem common_swap_protected (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z0 t : V} (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hty : t ≠ y) (htz : t ≠ z0)
    (f0 : (FanRoot G x y).Adj y z0) (hf0 : T.col.colour f0 ≠ T.gamma)
    (h0 : T.col.Missing z0 T.gamma) {m : Fin 6}
    (hmy : T.col.Missing y m) (hmt : T.col.Missing t m)
    (hgt : ¬ T.col.Missing t T.gamma) :
    ∃ U : Table G x y,
      U.gamma = T.gamma ∧ U.col.Missing t T.gamma ∧
      (∀ {v : V} (f : (FanRoot G x y).Adj y v), U.col.colour f = T.col.colour f) ∧
      (∀ {v w : V} (g : (FanRoot G x y).Adj v w),
        T.col.colour g ≠ T.gamma → T.col.colour g ≠ m → U.col.colour g = T.col.colour g) ∧
      (∀ {v : V} (g : (FanRoot G x y).Adj v t),
        U.col.colour g = Equiv.swap T.gamma m (T.col.colour g)) ∧
      U.col.Missing z0 T.gamma := by
  classical
  have hmg : m ≠ T.gamma := fun h => T.py (h ▸ hmy)
  have hmf : m ≠ T.col.colour f0 := fun h => hmy f0 h.symm
  have h0m : ¬ T.col.Missing z0 m := fun h =>
    hmg (stem_missing_only R hG T hz0x hz0y f0 hf0 h)
  have hl := stem_link R hG T hz0x hz0y f0 hf0 h0 hmg hmf (.inr rfl) hmy
  have hsep : ¬ (T.col.twoColour T.gamma m).Reachable t y := by
    intro h
    exact T.col.three_kempe_ends_separate hz0y.symm hty.symm htz.symm
      (endpoint_of_present_missing T.col T.py hmy)
      (endpoint_of_missing_present T.col h0 h0m)
      (endpoint_of_present_missing T.col hgt hmt) hl.symm h.symm
  have hsep0 : ¬ (T.col.twoColour T.gamma m).Reachable t z0 :=
    fun h => hsep (h.trans hl)
  let ψ := T.col.kempeSwap T.gamma m t
  have hpx : ¬ ψ.Missing x T.gamma := by
    have hmx : ¬ T.col.Missing x m := fun h => hG ⟨T.col.restoreEdge m h hmy⟩
    by_cases h : (T.col.twoColour T.gamma m).Reachable t x
    · intro hm
      have hh := (T.col.missing_kempeSwap T.gamma m T.gamma t x h).1 hm
      rw [Equiv.swap_apply_left] at hh
      exact hmx hh
    · exact fun hm => T.px ((T.col.missing_kempeSwap_of_not_reachable T.gamma m T.gamma t x h).1 hm)
  let U : Table G x y := ⟨ψ,T.gamma,hpx,
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable T.gamma m T.gamma t y hsep).1 h)⟩
  refine ⟨U,rfl,(T.col.missing_kempeSwap T.gamma m T.gamma t t SimpleGraph.Reachable.rfl).2
    (by rw [Equiv.swap_apply_left]; exact hmt),
    fun f => T.col.kempeSwap_colour_of_not_reachable _ _ f hsep,?_,?_,
    (T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ hsep0).2 h0⟩
  · intro v w g hg hm
    change ψ.colour g = T.col.colour g
    by_cases h : (T.col.twoColour T.gamma m).Reachable t v
    · rw [T.col.kempeSwap_colour_of_reachable _ _ g h,Equiv.swap_apply_of_ne_of_ne hg hm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ g h
  · intro v g
    exact (ψ.symmetric g).trans ((T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl).trans
      (congrArg (Equiv.swap T.gamma m) (T.col.symmetric g.symm)))

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.centre_vacancy_low
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.common_swap_protected
end

-- Generalized from AuditR86NearSixNoncommonPair (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- CLMZ Case 1.1, first subcase, on actual six-colour tables.
Both stems are noncommon, and the retained nonfull stem excludes
a strong arm on the other stem. -/
theorem noncommon_low_noncommon_impossible (hG : ¬ HasKColouring G 6)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (hzx : z ≠ x) (htx : t ≠ x) (hty : t ≠ y)
    (h0 : G.degree z0 < 6) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma) : False := by
  classical
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hcnt := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham := (mem_filter.mp ha).2
  have he := stem_missing_only R hG T hz0x hz0y f0 hf0 ham
  have h0γ : T.col.Missing z0 T.gamma := he ▸ ham
  have htz : t ≠ z0 := by
    intro h
    subst t
    exact h0γ g.symm ((T.col.symmetric g.symm).trans hg)
  obtain ⟨U,m,hU,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have h0U : U.col.Missing z0 U.gamma := hU.1.symm ▸ hU.2.2.2.2.2 z0 h0γ
  have hf0U : U.col.colour f0 ≠ U.gamma := by
    rw [hU.2.2.2.1 f0,hU.1]; exact hf0
  have hfU : U.col.colour f ≠ U.gamma := by
    rw [hU.2.2.2.1 f,hU.1]; exact hf
  have hgU : U.col.colour g = U.gamma := (hU.2.2.2.2.1 g hg).trans hU.1.symm
  have hgt : ¬ U.col.Missing t U.gamma := fun h =>
    h g.symm ((U.col.symmetric g.symm).trans hgU)
  obtain ⟨W,hW,_,hstar,_,harm,_⟩ :=
    common_swap_protected R hG U hz0x hz0y hty htz f0 hf0U h0U hmy hmt hgt
  have hfW : W.col.colour f ≠ W.gamma := by rw [hstar f,hW]; exact hfU
  have hgW := strong_arm R hG W hzx htx hty ht f g hfW
  have heW : W.col.colour g = m := by rw [harm g,hgU,Equiv.swap_apply_left]
  exact U.py ((heW.symm.trans (hgW.trans hW)) ▸ hmy)

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.noncommon_low_noncommon_impossible
end

-- Generalized from AuditR86NearSixArmNormalize (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- The retained noncommon stem ends at degree at least five. -/
theorem stem_degree (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    (f : (FanRoot G x y).Adj y z) (hf : T.col.colour f ≠ T.gamma) :
    5 ≤ G.degree z := by
  classical
  have hc := T.col.degree_add_fanMissing R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hc
  have hsub : T.col.retainedMissing univ z ⊆ {T.gamma} := by
    intro a ha
    exact mem_singleton.mpr (stem_missing_only R hG T hzx hzy f hf (mem_filter.mp ha).2)
  have hcard := card_le_card hsub
  rw [card_singleton] at hcard
  omega

theorem cross_swap (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {t : V} (htx : t ≠ x) (hty : t ≠ y) {a m : Fin 6}
    (ha : T.col.Missing x a) (hm : T.col.Missing y m)
    (ht : T.col.Missing t a ∨ T.col.Missing t m) :
    ∃ U : Table G x y, Protected T U ∧
      (∀ c, U.col.Missing t c ↔ T.col.Missing t (Equiv.swap a m c)) ∧
      (∀ {v : V} (g : (FanRoot G x y).Adj v t),
        U.col.colour g = Equiv.swap a m (T.col.colour g)) ∧
      (∀ {v w : V} (g : (FanRoot G x y).Adj v w),
        T.col.colour g ≠ a → T.col.colour g ≠ m → U.col.colour g = T.col.colour g) := by
  classical
  obtain ⟨hx,hy⟩ := r46c_generic_exterior_separation hG R.edge T.col htx hty ha hm ht
  let ψ := T.col.kempeSwap a m t
  have hax : a ≠ T.gamma := fun h => T.px (h ▸ ha)
  have hmy : m ≠ T.gamma := fun h => T.py (h ▸ hm)
  let U : Table G x y := ⟨ψ,T.gamma,
    fun h => T.px ((T.col.missing_kempeSwap_of_not_reachable a m T.gamma t x hx).1 h),
    fun h => T.py ((T.col.missing_kempeSwap_of_not_reachable a m T.gamma t y hy).1 h)⟩
  have hfix {v w : V} (g : (FanRoot G x y).Adj v w)
      (hga : T.col.colour g ≠ a) (hgm : T.col.colour g ≠ m) :
      U.col.colour g = T.col.colour g := by
    change ψ.colour g = T.col.colour g
    by_cases h : (T.col.twoColour a m).Reachable t v
    · rw [T.col.kempeSwap_colour_of_reachable _ _ g h,Equiv.swap_apply_of_ne_of_ne hga hgm]
    · exact T.col.kempeSwap_colour_of_not_reachable _ _ g h
  refine ⟨U,⟨rfl,fun c => T.col.missing_kempeSwap_of_not_reachable _ _ c _ _ hx,
    fun c => T.col.missing_kempeSwap_of_not_reachable _ _ c _ _ hy,
    fun f => T.col.kempeSwap_colour_of_not_reachable _ _ f hy,?_,?_⟩,
    fun c => T.col.missing_kempeSwap _ _ c _ _ SimpleGraph.Reachable.rfl,?_,hfix⟩
  · intro v w f hf
    exact (hfix f (hf.trans_ne hax.symm) (hf.trans_ne hmy.symm)).trans hf
  · intro v hv
    by_cases h : (T.col.twoColour a m).Reachable t v
    · apply (T.col.missing_kempeSwap _ _ _ _ _ h).2
      rw [Equiv.swap_apply_of_ne_of_ne hax.symm hmy.symm]; exact hv
    · exact (T.col.missing_kempeSwap_of_not_reachable _ _ _ _ _ h).2 hv
  · intro v g
    exact (ψ.symmetric g).trans ((T.col.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl).trans
      (congrArg (Equiv.swap a m) (T.col.symmetric g.symm)))

/-- A common stem with a strong arm can have its arm colour
moved into the centre's missing palette, preserving the common
colour and the centre star. -/
theorem centre_arm (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 4)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf : T.col.colour f = T.gamma) :
    ∃ U : Table G x y, Protected T U ∧ U.col.Missing y (U.col.colour g) := by
  classical
  obtain ⟨S,m,hS,hmy,hmt⟩ := centre_vacancy_low R hG T htx hty ht
  have hfS : S.col.colour f = S.gamma := (hS.2.2.2.1 f).trans (hf.trans hS.1.symm)
  have hgS : S.col.colour g ≠ S.gamma := fun h =>
    S.col.proper g f.symm hty (h.trans (hfS.symm.trans (S.col.symmetric f)))
  rcases palette R hG S hgS with hax | hay
  · obtain ⟨U,hU,_,harm,_⟩ := cross_swap R hG S htx hty hax hmy (.inr hmt)
    have he : U.col.colour g = m := by rw [harm g,Equiv.swap_apply_left]
    exact ⟨U,protected_trans hS hU,he.symm ▸ (hU.2.2.1 _).2 hmy⟩
  · exact ⟨S,hS,hay⟩

/-- With a protected arm colour missing at the centre, obtain
a second centre vacancy at the remote low end without changing
that arm. -/
theorem other_centre_vacancy (hG : ¬ HasKColouring G 6) (T : Table G x y)
    {z t : V} (htx : t ≠ x) (hty : t ≠ y) (ht : G.degree t ≤ 4)
    (g : (FanRoot G x y).Adj z t)
    (hb : T.col.Missing y (T.col.colour g)) :
    ∃ (U : Table G x y) (m : Fin 6), Protected T U ∧
      U.col.Missing y m ∧ U.col.Missing t m ∧ U.col.colour g = T.col.colour g := by
  classical
  have hc := T.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hc
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.gamma}:Finset (Fin 6)).card < (T.col.retainedMissing univ t).card by simp; omega)
  have hat := (mem_filter.mp ha).2
  have hag : a ≠ T.gamma := fun h => han (by simp [h])
  have hab : T.col.colour g ≠ a := fun h =>
    hat g.symm ((T.col.symmetric g.symm).trans h)
  rcases palette R hG T hag with hax | hay
  · have hcy := T.col.degree_add_fanMissing R.edge y
    have hdy := R.dy
    simp at hcy
    obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({T.col.colour g}:Finset (Fin 6)).card < (T.col.retainedMissing univ y).card by simp; omega)
    have hmy := (mem_filter.mp hm).2
    have hbm : T.col.colour g ≠ m := fun h => hmn (by simp [h])
    obtain ⟨U,hU,hmiss,_,hfix⟩ := cross_swap R hG T htx hty hax hmy (.inl hat)
    exact ⟨U,m,hU,(hU.2.2.1 _).2 hmy,
      (hmiss m).2 (by rw [Equiv.swap_apply_right]; exact hat),hfix g hab hbm⟩
  · exact ⟨T,a,protected_refl T,hay,hat,rfl⟩

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.stem_degree
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.cross_swap
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.centre_arm
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.other_centre_vacancy
end

-- Generalized from AuditR86NearSixCaseOne (fixed R87 remains unchanged).
open Main7 Finset Main7.ProperEdgeColouring
section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 10000000
namespace Main7A2.Lean2Equality.Physical.NearSixAny
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

theorem common_arm_end_present (hG : ¬ HasKColouring G 6)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y) (hty : t ≠ y) (ht0 : t ≠ z0)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (h0 : T.col.Missing z0 T.gamma)
    (hf : T.col.colour f = T.gamma) (hg : T.col.Missing y (T.col.colour g)) :
    ¬ T.col.Missing t T.gamma := by
  intro ht
  let b := T.col.colour g
  have hbg : b ≠ T.gamma := fun h => T.py (h ▸ hg)
  have hbf : b ≠ T.col.colour f0 := fun h => hg f0 h.symm
  have h0b : ¬ T.col.Missing z0 b := fun h =>
    hbg (stem_missing_only R hG T hz0x hz0y f0 hf0 h)
  have htb : ¬ T.col.Missing t b := fun h => h g.symm (T.col.symmetric g.symm)
  have hl := stem_link R hG T hz0x hz0y f0 hf0 h0 hbg hbf (.inr rfl) hg
  have h1 : (T.col.twoColour T.gamma b).Adj y z := ⟨f,.inl hf⟩
  have h2 : (T.col.twoColour T.gamma b).Adj z t := ⟨g,.inr rfl⟩
  exact T.col.three_kempe_ends_separate hz0y.symm hty.symm ht0.symm
    (endpoint_of_present_missing T.col T.py hg)
    (endpoint_of_missing_present T.col h0 h0b)
    (endpoint_of_missing_present T.col ht htb) hl.symm (h1.reachable.trans h2.reachable)

/-- CLMZ Case 1.1, second subcase: the other stem is common.
Use the protected centre vacancy and the same real component
twice, once for presence and once for the contradiction. -/
theorem noncommon_low_common_impossible (hG : ¬ HasKColouring G 6)
    (T : Table G x y) {z0 z t : V}
    (hz0x : z0 ≠ x) (hz0y : z0 ≠ y)
    (htx : t ≠ x) (hty : t ≠ y)
    (h0 : G.degree z0 < 6) (ht : G.degree t ≤ 4)
    (f0 : (FanRoot G x y).Adj y z0) (f : (FanRoot G x y).Adj y z)
    (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f = T.gamma) : False := by
  classical
  have hz5 := stem_degree R hG T hz0x hz0y f0 hf0
  have ht0 : t ≠ z0 := fun h => by rw [h] at ht; omega
  have hc := T.col.degree_add_fanMissing R.edge z0
  simp only [hz0x,hz0y,or_self,ite_false,Nat.add_zero] at hc
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z0).card by omega)
  have ham := (mem_filter.mp ha).2
  have h0γ : T.col.Missing z0 T.gamma :=
    stem_missing_only R hG T hz0x hz0y f0 hf0 ham ▸ ham
  obtain ⟨S,hS,hbS⟩ := centre_arm R hG T htx hty ht f g hf
  obtain ⟨U,m,hU,hmy,hmt,hgU⟩ := other_centre_vacancy R hG S htx hty ht g hbS
  have hTU := protected_trans hS hU
  have hf0U : U.col.colour f0 ≠ U.gamma := by rw [hTU.2.2.2.1 f0,hTU.1]; exact hf0
  have hfU : U.col.colour f = U.gamma := by rw [hTU.2.2.2.1 f,hTU.1]; exact hf
  have h0U : U.col.Missing z0 U.gamma :=
    hTU.1.symm ▸ hTU.2.2.2.2.2 z0 h0γ
  have hbU : U.col.Missing y (U.col.colour g) := hgU.symm ▸ (hU.2.2.1 _).2 hbS
  have htU := common_arm_end_present R hG U hz0x hz0y hty ht0 f0 f g hf0U h0U hfU hbU
  have hbg : U.col.colour g ≠ U.gamma := fun h => U.py (h ▸ hbU)
  have hbm : U.col.colour g ≠ m := fun h =>
    hmt g.symm ((U.col.symmetric g.symm).trans h)
  obtain ⟨W,hW,htW,hstar,hfix,_,h0W⟩ :=
    common_swap_protected R hG U hz0x hz0y hty ht0 f0 hf0U h0U hmy hmt htU
  have hf0W : W.col.colour f0 ≠ W.gamma := by rw [hstar f0,hW]; exact hf0U
  have hfW : W.col.colour f = W.gamma := by rw [hstar f,hW]; exact hfU
  have h0W' : W.col.Missing z0 W.gamma := hW.symm ▸ h0W
  have hbW : W.col.Missing y (W.col.colour g) := by
    rw [hfix g hbg hbm]
    intro v e he
    exact hbU e ((hstar e).symm.trans he)
  exact (common_arm_end_present R hG W hz0x hz0y hty ht0 f0 f g hf0W h0W' hfW hbW)
    (hW.symm ▸ htW)

/-- The whole nonfull-neighbour case of the six-colour instance
of CLMZ Lemma 2.11, with no additional colouring assumptions. -/
theorem extra_nonfull_good (hF : EdgeMinimalObstruction G 6)
    (hcap : ∀ v, G.degree v ≤ 6)
    {z0 : V} (e0 : G.Adj y z0) (hz0x : z0 ≠ x) (h0 : G.degree z0 < 6) :
    G.degree y - 2 ≤ (GoodSixSlots G y x).card := by
  classical
  obtain ⟨φ⟩ := hF.colour_delete_edge R.edge
  obtain ⟨γ,hγ⟩ := AuditGeneralPalette.near_common_unique hF.uncolourable R.edge
    (by exact R.sum) φ
  have hmem : γ ∈ AuditGeneralPalette.commonPresent φ := by rw [hγ]; simp
  let T : Table G x y := ⟨φ,γ,(mem_filter.mp hmem).2.1,(mem_filter.mp hmem).2.2⟩
  let A := ((G.neighborFinset y).filter (fun w => G.degree w = 6 ∧ w ≠ x))
  have hA : G.degree y - 2 ≤ A.card := by
    have h := hF.vizing_adjacency hcap R.edge.symm
    change 7 ≤ G.degree x + A.card at h
    have hsum := R.sum
    omega
  have hsub : A ⊆ GoodSixSlots G y x := by
    intro z hz
    obtain ⟨hzN,hz6,hzx⟩ := mem_filter.mp hz
    have ez := (G.mem_neighborFinset y z).1 hzN
    have hzz0 : z ≠ z0 := fun h => by rw [h] at hz6; omega
    refine mem_filter.mpr ⟨hzN,hzx,hz6,?_⟩
    intro t hty htx ezt
    by_contra h
    have ht : G.degree t ≤ 4 := by omega
    let f0 : (FanRoot G x y).Adj y z0 :=
      (fanRoot_adj_of_ne e0.symm hz0x e0.ne.symm).symm
    let f : (FanRoot G x y).Adj y z :=
      (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
    let g : (FanRoot G x y).Adj z t :=
      (fanRoot_adj_of_ne ezt.symm htx hty).symm
    by_cases hf0 : T.col.colour f0 = T.gamma
    · exact common_low_stem_impossible R hF.uncolourable T hz0x e0.ne.symm hzx htx hty
        hzz0 h0 ht f0 f g hf0
    · by_cases hf : T.col.colour f = T.gamma
      · exact noncommon_low_common_impossible R hF.uncolourable T hz0x e0.ne.symm htx hty h0 ht f0 f g hf0 hf
      · exact noncommon_low_noncommon_impossible R hF.uncolourable T hz0x e0.ne.symm hzx htx hty h0 ht f0 f g hf0 hf
  exact hA.trans (card_le_card hsub)

end Main7A2.Lean2Equality.Physical.NearSixAny
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.common_arm_end_present
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.noncommon_low_common_impossible
#print axioms Main7A2.Lean2Equality.Physical.NearSixAny.extra_nonfull_good
end
