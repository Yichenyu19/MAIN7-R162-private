import Main7A2.AuditQuarticPalette
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem quartic_pair_ne {u v w z : V} (huw : u ≠ w) (huz : u ≠ z) :
    s(u,v) ≠ s(w,z) := by
  intro h
  rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (w,z))).mp h with h | h
  · exact huw (congrArg Prod.fst h)
  · exact huz (congrArg Prod.fst h)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Move the deleted root to the full support w and refill its
remote leg using the old stem colour. The returned table is a
colouring of the actual new deletion, not an abstract palette. -/
theorem quartic_arm_pivot (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (e : G.Adj x y) {w z : V}
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hzx : z ≠ x) (hzy : z ≠ y)
    (hxa : φ.Missing x (φ.colour f)) (hza : φ.Missing z (φ.colour f)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G w y) 7,
      (∀ {u v : V} (h : (FanRoot G x y).Adj u v)
        (h' : (FanRoot G w y).Adj u v), s(u,v) ≠ s(w,z) →
          ψ.colour h' = φ.colour h) ∧
      (∀ p, φ.Missing y p → ψ.Missing y p) ∧
      (∀ {v : V} {p : Fin 7}, v ≠ y → v ≠ x → p ≠ φ.colour f →
        φ.Missing v p → ψ.Missing v p) ∧
      (∀ {p : Fin 7}, p ≠ φ.colour f → φ.Missing x p → ψ.Missing x p) ∧
      (∀ h : (FanRoot G w y).Adj y x, ψ.colour h = φ.colour f) ∧
      (∀ h : (FanRoot G w y).Adj w z, ψ.colour h = φ.colour f) ∧
      ψ.Missing w (φ.colour g) ∧ ψ.Missing z (φ.colour g) := by
  classical
  obtain ⟨ρ,hkeep,hy,haway,hx,hfill,hw⟩ := quartic_move_root φ e f hxa
  have g' : (FanRoot G w y).Adj w z :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1.symm g.ne.symm hzy).symm
  obtain ⟨ψ,hcol,hkeep',hmiss,hwm,hzm⟩ :=
    recolour_edge_exact ρ g' hw (haway hzy hzx hza)
  refine ⟨ψ,?_,?_,?_,?_,?_,fun _ => hcol,?_,?_⟩
  · intro u v h h' hne
    exact (hkeep' h' hne).trans (hkeep h h')
  · intro p hp
    exact hmiss (.inr ⟨f.ne,hzy.symm⟩) ((hy p).2 hp)
  · intro v p hvy hvx hp hm
    exact hmiss (.inl hp) (haway hvy hvx hm)
  · intro p hp hm
    exact hmiss (.inl hp) (hx hp hm)
  · intro h
    exact (hkeep' h (quartic_pair_ne f.ne hzy.symm)).trans (hfill h)
  · rw [← hkeep g g']; exact hwm
  · rw [← hkeep g g']; exact hzm

/-- The original common palette is recovered from the two missing
colours at the six root and preservation of the four-side deficits. -/
theorem quartic_common_after_return (R : FourSixRoot G x y)
    {φ ψ : ProperEdgeColouring (FanRoot G x y) 7} {a b c : Fin 7}
    (P : QuarticPalette φ a b c)
    (ha : ψ.Missing x a) (hb : ψ.Missing x b)
    (hy : ∀ p, φ.Missing y p → ψ.Missing y p) :
    c ∈ commonPresent ψ := by
  classical
  have hcount := ψ.degree_add_fanMissing R.edge x
  simp only [R.dx,true_or,ite_true] at hcount
  have hx : ψ.retainedMissing univ x = {a,b} := by
    symm
    apply eq_of_subset_of_card_le
    · intro m hm
      simp only [mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl
      · simp [retainedMissing,ha]
      · simp [retainedMissing,hb]
    · rw [card_pair P.ab]; omega
  have hy0 := φ.degree_add_fanMissing R.edge y
  have hy1 := ψ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hy0 hy1
  have hyS : φ.retainedMissing univ y ⊆ ψ.retainedMissing univ y := by
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,hy p (mem_filter.mp hp).2⟩
  have hyE := eq_of_subset_of_card_le hyS (by omega)
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · intro h
    have hm : c ∈ ψ.retainedMissing univ x := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [hx] at hm
    simp only [mem_insert,mem_singleton] at hm
    exact hm.elim P.ca P.cb
  · intro h
    have hm : c ∈ ψ.retainedMissing univ y := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [← hyE] at hm
    exact (mem_filter.mp P.common).2.2 (mem_filter.mp hm).2

/-- Prepare a vacancy in the four-side missing palette without
losing the first six-side vacancy or changing common-colour legs. -/
theorem quartic_prepare_a_y (hc : SevenCritical G) (R : FourSixRoot G x y)
    {z : V} (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {a b c : Fin 7}
    (P : QuarticPalette φ a b c) (hzc : ¬ φ.Missing z c) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      QuarticPalette ψ a b c ∧
      (∀ p, ψ.Missing y p ↔ φ.Missing y p) ∧
      (∀ {v : V} (e : (FanRoot G x y).Adj y v), ψ.colour e = φ.colour e) ∧
      (∀ {u v : V} (e : (FanRoot G x y).Adj u v),
        φ.colour e = c → ψ.colour e = c) ∧
      ψ.Missing z a ∧ ∃ p, ψ.Missing y p ∧ ψ.Missing z p := by
  classical
  obtain ⟨k,hk,_⟩ := quartic_y_missing_avoiding R φ ∅ (by simp)
  obtain ⟨ρ,hx,hy,hs,he,hza⟩ := quartic_prepare_a hc R hxz hyz hz φ P hk hzc
  have P' := P.transfer hx hy
  have hkeep {u v : V} (e : (FanRoot G x y).Adj u v) (h : φ.colour e = c) :
      ρ.colour e = c := (he e (.inl h)).trans h
  by_cases h : ∃ p, ρ.Missing y p ∧ ρ.Missing z p
  · exact ⟨ρ,P',hy,hs,hkeep,hza,h⟩
  have hzc' : ¬ ρ.Missing z c := by
    intro hm
    have hφ := φ.exists_colour_of_not_missing hzc
    obtain ⟨w,g,hg⟩ := hφ
    exact hm g (hkeep g hg)
  obtain ⟨m,hmz,hmn⟩ := quartic_low_missing_avoiding R hxz hyz hz ρ {a} (by simp)
  have hmb : m = b := by
    rcases P'.colour_cases hc R m with hm | hm | hm | hm
    · exact False.elim (hmn (by simp [hm]))
    · exact hm
    · exact False.elim (hzc' (hm ▸ hmz))
    · exact False.elim (h ⟨m,hm,hmz⟩)
  obtain ⟨p,hp,_⟩ := quartic_y_missing_avoiding R ρ ∅ (by simp)
  obtain ⟨ψ,hx',hy',hs',he',hm',_,hpz⟩ :=
    quartic_exterior_swap hc R.edge hxz.symm hyz.symm ρ P'.bx hp (.inl (hmb ▸ hmz))
  obtain ⟨hpa,hpb,hpc⟩ := P'.missing_y_ne hc hp
  refine ⟨ψ,P'.transfer hx' hy',fun q => (hy' q).trans (hy q),
    fun e => (hs' e).trans (hs e),?_,hm' P.ab hpa.symm hza,
    p,(hy' p).2 hp,hpz.2 (hmb ▸ hmz)⟩
  intro u v e h
  have hc' := hkeep e h
  exact (he' e (hc'.trans_ne P.cb) (hc'.trans_ne hpc.symm)).trans hc'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.quartic_pair_ne
#print axioms Main7A2.AuditSpecial.quartic_arm_pivot
#print axioms Main7A2.AuditSpecial.quartic_common_after_return
#print axioms Main7A2.AuditSpecial.quartic_prepare_a_y
