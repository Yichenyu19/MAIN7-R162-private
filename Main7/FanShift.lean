import Main7.EdgeRecovery
import Main7.Kernel

namespace Main7

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

abbrev FanRoot (G : SimpleGraph V) (x y : V) : SimpleGraph V :=
  G.deleteEdges ({s(x, y)} : Set (Sym2 V))

private theorem fan_pair_left {v w x y : V} (h : s(v, w) = s(x, y)) :
    v = x ∨ v = y := by
  rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (x, y))).mp h with h | h
  · exact .inl (congrArg Prod.fst h)
  · exact .inr (congrArg Prod.fst h)

private theorem fan_pair_fixed {v w u : V} (h : s(v, w) = s(v, u)) : w = u := by
  rcases (Sym2.mk_eq_mk_iff (p := (v, w)) (q := (v, u))).mp h with h | h
  · exact congrArg Prod.snd h
  · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)

theorem fanRoot_adj_iff {x y v w : V} :
    (FanRoot G x y).Adj v w ↔ G.Adj v w ∧ s(v, w) ≠ s(x, y) := by
  simp only [FanRoot, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

theorem fanRoot_spoke_iff {x y v : V} :
    (FanRoot G x y).Adj x v ↔ G.Adj x v ∧ v ≠ y := by
  rw [fanRoot_adj_iff]
  exact and_congr_right (fun _ ↦
    ⟨fun h hv ↦ h (congrArg (fun t ↦ s(x, t)) hv), fun h he ↦ h (fan_pair_fixed he)⟩)

theorem fanRoot_adj_of_ne {x y v w : V} (h : G.Adj v w) (hvx : v ≠ x) (hvy : v ≠ y) :
    (FanRoot G x y).Adj v w :=
  fanRoot_adj_iff.mpr ⟨h, fun he ↦ (fan_pair_left he).elim hvx hvy⟩

namespace ProperEdgeColouring

/-- 换根时留在两张色表里的原边逐边保色，中心缺色不变，其他旧叶缺色可保留。 -/
structure FanMove {x y z : V} (φ : ProperEdgeColouring (FanRoot G x y) k)
    (ψ : ProperEdgeColouring (FanRoot G x z) k) : Prop where
  colour_kept : ∀ {v w : V} (h : (FanRoot G x y).Adj v w)
    (h' : (FanRoot G x z).Adj v w), ψ.colour h' = φ.colour h
  missing_centre : ∀ a, ψ.Missing x a ↔ φ.Missing x a
  missing_away : ∀ {v : V}, v ≠ x → v ≠ y → ∀ {a}, φ.Missing v a → ψ.Missing v a

/-- 把有色原边的颜色迁给空根边。新旧空边以外的每条原边保持其颜色。 -/
theorem exists_fanMove {x y z : V} (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hxy : G.Adj x y) (hxz : (FanRoot G x y).Adj x z)
    (hy : φ.Missing y (φ.colour hxz)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x z) k,
      φ.FanMove ψ ∧
      ∀ h : (FanRoot G x z).Adj x y, ψ.colour h = φ.colour hxz := by
  let target := FanRoot G x z
  let core := FanRoot target x y
  have core_le : core ≤ FanRoot G x y := by
    intro v w h
    obtain ⟨h', hxy'⟩ := fanRoot_adj_iff.mp h
    exact fanRoot_adj_iff.mpr ⟨(fanRoot_adj_iff.mp h').1, hxy'⟩
  let ρ := φ.restrict core_le
  let d := φ.colour hxz
  have hx : ρ.Missing x d := by
    intro v h he
    have hvz : v ≠ z := (fanRoot_spoke_iff.mp (fanRoot_adj_iff.mp h).1).2
    exact φ.proper (core_le h) hxz hvz he
  have hy' : ρ.Missing y d := by
    intro w h
    exact hy (core_le h)
  let ψ := ρ.restoreEdge d hx hy'
  have hkept {v w} (h : (FanRoot G x y).Adj v w) (h' : target.Adj v w) :
      ψ.colour h' = φ.colour h := by
    let hcore : core.Adj v w := fanRoot_adj_iff.mpr ⟨h', (fanRoot_adj_iff.mp h).2⟩
    exact ρ.restoreEdge_colour_on_retained d hx hy' hcore
  have hroot (h : target.Adj x y) : ψ.colour h = d :=
    ρ.restoreEdge_colour_on_root d hx hy' h
  refine ⟨ψ, ⟨hkept, ?_, ?_⟩, hroot⟩
  · intro a
    have hxy' : target.Adj x y :=
      fanRoot_spoke_iff.mpr ⟨hxy, (fanRoot_spoke_iff.mp hxz).2.symm⟩
    constructor
    · intro hm v h
      by_cases hvz : v = z
      · subst v
        change d ≠ a
        exact (hroot hxy') ▸ hm hxy'
      · have h' : target.Adj x v := fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp h).1, hvz⟩
        rw [← hkept h h']
        exact hm h'
    · intro hm v h
      by_cases hvy : v = y
      · subst v
        rw [hroot h]
        exact hm hxz
      · have h' : (FanRoot G x y).Adj x v :=
          fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp h).1, hvy⟩
        rw [hkept h' h]
        exact hm h'
  · intro v hvx hvy a hm w h
    have h' := fanRoot_adj_of_ne (fanRoot_adj_iff.mp h).1 hvx hvy
    rw [hkept h' h]
    exact hm h'

/-- 扇中一条可移根的依赖链。各关系取自同一张真实色表。 -/
inductive FanRoute {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k) :
    V → List V → V → Prop
  | nil (v : V) : FanRoute φ v [] v
  | cons {v w t : V} {L : List V} (h : (FanRoot G x r).Adj x w)
      (hm : φ.Missing v (φ.colour h)) (tail : FanRoute φ w L t) :
      FanRoute φ v (w :: L) t

theorem FanRoute.end_mem {x r v t : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {L : List V} (h : φ.FanRoute v L t) : t ∈ v :: L := by
  induction h with
  | nil => simp
  | cons _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem FanRoute.snoc {x r v t w : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {L : List V} (h : φ.FanRoute v L t) (e : (FanRoot G x r).Adj x w)
    (hm : φ.Missing t (φ.colour e)) : φ.FanRoute v (L ++ [w]) w := by
  induction h with
  | nil => exact .cons e hm (.nil _)
  | cons he hme _ ih => exact .cons he hme (ih hm)

private theorem FanRoute.end_ne_centre {x r v t : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {L : List V}
    (hp : φ.FanRoute v L t) (hv : v ≠ x) : t ≠ x := by
  induction hp with
  | nil => exact hv
  | cons e _ _ ih => exact ih e.ne.symm

/-- 一次迁根保留不再经过旧根或新空边的扇链后段。 -/
theorem FanMove.keep_fanRoute {x y z v t : V}
    {φ : ProperEdgeColouring (FanRoot G x y) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k} (hmv : φ.FanMove ψ) {L : List V}
    (hp : φ.FanRoute v L t) (hvx : v ≠ x) (hvy : v ≠ y) (hyL : y ∉ L) (hzL : z ∉ L) :
    ψ.FanRoute v L t := by
  induction hp with
  | nil => exact .nil _
  | @cons v w t L e hm hp ih =>
    have hwz : w ≠ z := fun he ↦ hzL (by simp [he])
    have hwy : w ≠ y := fun he ↦ hyL (by simp [he])
    have e' : (FanRoot G x z).Adj x w :=
      fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp e).1, hwz⟩
    apply FanRoute.cons e'
    · rw [hmv.colour_kept e e']
      exact hmv.missing_away hvx hvy hm
    · exact ih e.ne.symm hwy (fun h ↦ hyL (List.mem_cons_of_mem _ h))
        (fun h ↦ hzL (List.mem_cons_of_mem _ h))

/-- 沿无重复顶点的扇链迁根，中心的缺色和最后一叶的原缺色均可用于补边。 -/
theorem exists_shiftAlongFan {x y t : V} (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hxy : G.Adj x y) {L : List V} (hp : φ.FanRoute y L t) (hnd : (y :: L).Nodup) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x t) k,
      (∀ a, ψ.Missing x a ↔ φ.Missing x a) ∧
      (∀ a, φ.Missing t a → ψ.Missing t a) := by
  induction L generalizing y φ with
  | nil =>
    cases hp
    exact ⟨φ, fun _ ↦ Iff.rfl, fun _ ↦ id⟩
  | cons z L ih =>
    cases hp with
    | cons hxz hy hp =>
      obtain ⟨ψ, hm, _⟩ := φ.exists_fanMove hxy hxz hy
      obtain ⟨hyn, hnd'⟩ := List.nodup_cons.mp hnd
      have hzL := (List.nodup_cons.mp hnd').1
      have hzy : z ≠ y := (fanRoot_spoke_iff.mp hxz).2
      have hyL : y ∉ L := fun hv ↦ hyn (List.mem_cons_of_mem _ hv)
      have hp' := hm.keep_fanRoute hp hxz.ne.symm hzy hyL hzL
      obtain ⟨χ, hxχ, htχ⟩ := ih ψ (fanRoot_adj_iff.mp hxz).1 hp' hnd'
      have hty : t ≠ y := fun he ↦ hyn (he ▸ hp.end_mem)
      have htx : t ≠ x := hp.end_ne_centre hxz.ne.symm
      exact ⟨χ, fun a ↦ (hxχ a).trans (hm.missing_centre a),
        fun a ht ↦ htχ a (hm.missing_away htx hty ht)⟩

/-- 一条实际扇链的终点与中心不能共缺一色，否则迁根并补回实际空边。 -/
theorem FanRoute.no_common_missing {x y t : V} {φ : ProperEdgeColouring (FanRoot G x y) k}
    {L : List V} (hp : φ.FanRoute y L t) (hnd : (y :: L).Nodup) (hxy : G.Adj x y)
    (hG : ¬ HasKColouring G k) {a : Fin k} (hx : φ.Missing x a) (ht : φ.Missing t a) :
    False := by
  obtain ⟨ψ, hxψ, htψ⟩ := φ.exists_shiftAlongFan hxy hp hnd
  exact hG ⟨ψ.restoreEdge a ((hxψ a).2 hx) (htψ a ht)⟩

end ProperEdgeColouring

end Main7

