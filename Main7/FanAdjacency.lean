import Main7.FanShift
import Main7.KempeCapacity
import Main7.PhysicalSlots
import Main7.Critical

open Finset
open scoped BigOperators

namespace Main7.ProperEdgeColouring

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- 缺色判定的反面是一条实际使用该色的边。 -/
theorem exists_colour_of_not_missing (φ : ProperEdgeColouring G k) {v : V} {a : Fin k}
    (h : ¬ φ.Missing v a) : ∃ w, ∃ e : G.Adj v w, φ.colour e = a := by
  classical
  simpa only [Missing, not_forall, not_not] using h

private theorem missing_kempeSwap_of_present_both (φ : ProperEdgeColouring G k)
    {a b c : Fin k} {r v : V} (ha : ¬ φ.Missing v a) (hb : ¬ φ.Missing v b)
    (hc : φ.Missing v c) : (φ.kempeSwap a b r).Missing v c := by
  by_cases h : (φ.twoColour a b).Reachable r v
  · have hca : c ≠ a := fun he ↦ ha (he ▸ hc)
    have hcb : c ≠ b := fun he ↦ hb (he ▸ hc)
    exact (φ.missing_kempeSwap a b c r v h).2
      (by simpa only [Equiv.swap_apply_of_ne_of_ne hca hcb] using hc)
  · exact (φ.missing_kempeSwap_of_not_reachable a b c r v h).2 hc

private theorem twoColour_unique_neighbor_of_missing (φ : ProperEdgeColouring G k)
    {a b : Fin k} {v : V} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w, e, he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w, ⟨e, .inr he⟩, ?_⟩
  rintro u ⟨e', he' | he'⟩
  · exact False.elim (ha e' he')
  · by_contra hne
    exact φ.proper e' e hne (he'.trans he.symm)

/-- 同一完整双色分量内，三处互异的唯一邻点端点不能同时出现。 -/
theorem three_kempe_ends_separate [Fintype V] (φ : ProperEdgeColouring G k)
    {a b : Fin k} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ∃! w, (φ.twoColour a b).Adj x w) (hy : ∃! w, (φ.twoColour a b).Adj y w)
    (hz : ∃! w, (φ.twoColour a b).Adj z w) (hlink : (φ.twoColour a b).Reachable x y) :
    ¬ (φ.twoColour a b).Reachable x z := by
  classical
  intro hlink'
  let H := φ.twoColour a b
  let C := H.connectedComponentMk x
  let _ : Fintype C := Fintype.ofFinite C
  have mem (v : V) (hv : H.Reachable x v) : v ∈ C.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff C v).2
      (SimpleGraph.ConnectedComponent.sound hv.symm)
  let X : C := ⟨x, mem x SimpleGraph.Reachable.rfl⟩
  let Y : C := ⟨y, mem y hlink⟩
  let Z : C := ⟨z, mem z hlink'⟩
  have one (v : C) (hv : ∃! w, H.Adj (v : V) w) :
      C.toSimpleGraph.degree v = 1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    obtain ⟨w, hw, huniq⟩ := hv
    let W : C := ⟨w, C.mem_supp_of_adj_mem_supp v.property hw⟩
    refine ⟨W, hw, ?_⟩
    intro U hU
    exact Subtype.ext (huniq U hU)
  let S : Finset C := {X, Y, Z}
  have hsubset : S ⊆ univ.filter (fun v ↦ C.toSimpleGraph.degree v = 1) := by
    intro v hv
    have hv' : v = X ∨ v = Y ∨ v = Z := by simpa [S] using hv
    rcases hv' with rfl | rfl | rfl
    · simp [one X hx]
    · simp [one Y hy]
    · simp [one Z hz]
  have hS : S.card = 3 := by
    have hXY : X ≠ Y := fun h ↦ hxy (congrArg Subtype.val h)
    have hXZ : X ≠ Z := fun h ↦ hxz (congrArg Subtype.val h)
    have hYZ : Y ≠ Z := fun h ↦ hyz (congrArg Subtype.val h)
    simp [S, hXY, hXZ, hYZ]
  have hbound := (Finset.card_le_card hsubset).trans (φ.kempe_component_card_degree_one a b C)
  omega

private theorem twoColour_unique_neighbor_of_missing_right (φ : ProperEdgeColouring G k)
    {a b : Fin k} {v : V} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w, e, he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w, ⟨e, .inl he⟩, ?_⟩
  rintro u ⟨e', he' | he'⟩
  · by_contra hne
    exact φ.proper e' e hne (he'.trans he.symm)
  · exact False.elim (hb e' he')

variable [DecidableEq V]

/-- 扇从真实空边开始，每一新叶的原边颜色缺于某一已加入的叶。 -/
inductive IsVizingFan {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k) :
    Finset V → Prop
  | root : IsVizingFan φ {r}
  | insert {S : Finset V} {v w : V} (hS : IsVizingFan φ S) (hv : v ∈ S) (hw : w ∉ S)
      (e : (FanRoot G x r).Adj x w) (hm : φ.Missing v (φ.colour e)) :
      IsVizingFan φ (Insert.insert w S)

theorem IsVizingFan.root_mem {x r : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {S : Finset V} (h : φ.IsVizingFan S) : r ∈ S := by
  induction h with
  | root => simp
  | insert _ _ _ _ _ ih => exact Finset.mem_insert_of_mem ih

theorem IsVizingFan.adj {x r : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {S : Finset V} (h : φ.IsVizingFan S) (hxr : G.Adj x r) {t : V} (ht : t ∈ S) :
    G.Adj x t := by
  induction h with
  | root => simpa using (Finset.mem_singleton.mp ht) ▸ hxr
  | insert hS _ _ e _ ih =>
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (fanRoot_adj_iff.mp e).1
    · exact ih ht

theorem IsVizingFan.route {x r : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {S : Finset V} (h : φ.IsVizingFan S) {t : V} (ht : t ∈ S) :
    ∃ L, φ.FanRoute r L t ∧ (r :: L).Nodup ∧ ∀ v ∈ r :: L, v ∈ S := by
  induction h generalizing t with
  | root =>
    have ht' : t = r := Finset.mem_singleton.mp ht
    subst t
    exact ⟨[], .nil _, by simp, by simp⟩
  | @insert S v w hS hv hw e hm ih =>
    rcases Finset.mem_insert.mp ht with htw | htS
    · subst t
      obtain ⟨L, hp, hnd, hL⟩ := ih hv
      refine ⟨L ++ [w], hp.snoc e hm, ?_, ?_⟩
      · have hnot : w ∉ r :: L := fun he ↦ hw (hL w he)
        simpa only [List.concat_eq_append, List.cons_append] using
          (List.nodup_concat (r :: L) w).mpr ⟨hnot, hnd⟩
      · intro u hu
        change u ∈ (r :: L) ++ [w] at hu
        rcases List.mem_append.mp hu with hu | hu
        · exact Finset.mem_insert_of_mem (hL u hu)
        · exact Finset.mem_insert.mpr (.inl (List.mem_singleton.mp hu))
    · obtain ⟨L, hp, hnd, hL⟩ := ih htS
      exact ⟨L, hp, hnd, fun u hu ↦ Finset.mem_insert_of_mem (hL u hu)⟩

/-- 中心与每个扇叶互不共缺一色。 -/
theorem IsVizingFan.no_common_missing_with_centre {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (h : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) {v : V} (hv : v ∈ S)
    {a : Fin k} (ha : φ.Missing x a) (hav : φ.Missing v a) : False := by
  obtain ⟨L, hp, hnd, _⟩ := h.route hv
  exact hp.no_common_missing hnd hxr hG ha hav

omit [DecidableEq V] in
private theorem FanRoute.kempeSwap_away_from_centre {x r v t u : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {L : List V}
    (h : φ.FanRoute v L t) (hnd : (v :: L).Nodup) (a b : Fin k)
    (hx : ¬ (φ.twoColour a b).Reachable u x)
    (hkeep : ∀ w ∈ v :: L, w ≠ t → ∀ c, φ.Missing w c →
      (φ.kempeSwap a b u).Missing w c) :
    (φ.kempeSwap a b u).FanRoute v L t := by
  induction h with
  | nil => exact .nil _
  | @cons v w t L e hm hp ih =>
    rcases List.nodup_cons.mp hnd with ⟨hvn, hnd'⟩
    have hvt : v ≠ t := fun he ↦ hvn (he ▸ hp.end_mem)
    refine .cons e ?_ (ih hnd' (fun w hw ↦ hkeep w (List.mem_cons_of_mem _ hw)))
    rw [φ.kempeSwap_colour_of_not_reachable a b e hx]
    exact hkeep v (List.mem_cons_self) hvt _ hm

/-- 真实 Vizing 扇中的不同扇叶互不共缺一色。 -/
theorem IsVizingFan.missing_disjoint [Fintype V] {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (h : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) {a : Fin k} (ha : φ.Missing x a) :
    ∀ ⦃v w : V⦄, v ∈ S → w ∈ S → v ≠ w →
      ∀ ⦃b : Fin k⦄, φ.Missing v b → φ.Missing w b → False := by
  classical
  induction h with
  | root =>
    intro v w hv hw hne _ _ _
    exact hne ((Finset.mem_singleton.mp hv).trans (Finset.mem_singleton.mp hw).symm)
  | @insert S u z hS hu hz e he ih =>
    have hNew : φ.IsVizingFan (Insert.insert z S) := .insert hS hu hz e he
    have absentCentreAll (v : V) (hv : v ∈ Insert.insert z S) : ¬ φ.Missing v a :=
      hNew.no_common_missing_with_centre hxr hG hv ha
    have overlap (y : V) (hy : y ∈ S) (b : Fin k)
        (hby : φ.Missing y b) (hbz : φ.Missing z b) : False := by
      have hb : ¬ φ.Missing x b :=
        fun hbx ↦ hS.no_common_missing_with_centre hxr hG hy hbx hby
      have hbx (v : V) (hv : v ∈ S) (hvy : v ≠ y) : ¬ φ.Missing v b :=
        fun hvb ↦ ih hv hy hvy hvb hby
      have hay := absentCentreAll y (Finset.mem_insert_of_mem hy)
      have haz := absentCentreAll z (Finset.mem_insert_self z S)
      have hlink : (φ.twoColour a b).Reachable x y := by
        by_contra hlink
        have hnot : ¬ (φ.twoColour a b).Reachable y x := fun h ↦ hlink h.symm
        obtain ⟨L, hp, hnd, hL⟩ := hS.route hy
        have hp' := hp.kempeSwap_away_from_centre hnd a b hnot (by
          intro w hw hwy c hc
          exact φ.missing_kempeSwap_of_present_both
            (absentCentreAll w (Finset.mem_insert_of_mem (hL w hw)))
            (hbx w (hL w hw) hwy) hc)
        have hxa := (φ.missing_kempeSwap_of_not_reachable a b a y x hnot).2 ha
        have hya := (φ.missing_kempeSwap a b a y y SimpleGraph.Reachable.rfl).2
          (by simpa only [Equiv.swap_apply_left] using hby)
        exact hp'.no_common_missing hnd hxr hG hxa hya
      have hsep : ¬ (φ.twoColour a b).Reachable x z :=
        φ.three_kempe_ends_separate (hS.adj hxr hy).ne
          (fanRoot_adj_iff.mp e).1.ne
          (fun hh ↦ hz (hh ▸ hy))
          (φ.twoColour_unique_neighbor_of_missing ha hb)
          (φ.twoColour_unique_neighbor_of_missing_right hay hby)
          (φ.twoColour_unique_neighbor_of_missing_right haz hbz) hlink
      have hznotx : ¬ (φ.twoColour a b).Reachable z x := fun h ↦ hsep h.symm
      have hznoty : ¬ (φ.twoColour a b).Reachable z y :=
        fun h ↦ hznotx (h.trans hlink.symm)
      obtain ⟨L, hp, hnd, hL⟩ := hNew.route (Finset.mem_insert_self z S)
      have hp' := hp.kempeSwap_away_from_centre hnd a b hznotx (by
        intro w hw hwz c hc
        have hwS := (Finset.mem_insert.mp (hL w hw)).resolve_left hwz
        by_cases hwy : w = y
        · subst w
          exact (φ.missing_kempeSwap_of_not_reachable a b c z y hznoty).2 hc
        · exact φ.missing_kempeSwap_of_present_both
            (absentCentreAll w (hL w hw)) (hbx w hwS hwy) hc)
      have hxa := (φ.missing_kempeSwap_of_not_reachable a b a z x hznotx).2 ha
      have hza := (φ.missing_kempeSwap a b a z z SimpleGraph.Reachable.rfl).2
        (by simpa only [Equiv.swap_apply_left] using hbz)
      exact hp'.no_common_missing hnd hxr hG hxa hza
    intro v w hv hw hne b hbv hbw
    rcases Finset.mem_insert.mp hv with hvz | hvS
    · subst v
      exact overlap w ((Finset.mem_insert.mp hw).resolve_left hne.symm) b hbw hbv
    · rcases Finset.mem_insert.mp hw with hwz | hwS
      · subst w
        exact overlap v hvS b hbv hbw
      · exact ih hvS hwS hne hbv hbw

/-- 每条加入扇的有色星边使用某个扇叶的缺色。 -/
theorem IsVizingFan.spoke_colour_missing {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (h : φ.IsVizingFan S)
    {w : V} (hw : w ∈ S) (e : (FanRoot G x r).Adj x w) :
    ∃ v ∈ S, φ.Missing v (φ.colour e) := by
  induction h with
  | root =>
    exact False.elim ((fanRoot_spoke_iff.mp e).2 (Finset.mem_singleton.mp hw))
  | @insert S v u hS hv hu e' hm ih =>
    rcases Finset.mem_insert.mp hw with hwu | hwS
    · subst w
      exact ⟨v, Finset.mem_insert_of_mem hv, hm⟩
    · obtain ⟨t, ht, htm⟩ := ih hwS
      exact ⟨t, Finset.mem_insert_of_mem ht, htm⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- 真根边端点的缺色数比原图度亏多一，其余顶点的缺色数等于原图度亏。 -/
theorem degree_add_fanMissing {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k)
    (hxr : G.Adj x r) (v : V) :
    G.degree v + (φ.retainedMissing univ v).card = k + if v = x ∨ v = r then 1 else 0 := by
  classical
  have hd : (φ.rootedRetention univ).degree v = G.degree v := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset, φ.rootedRetention_univ hxr]
  have h := φ.degree_rootedRetention_add_missing univ hxr v
  by_cases he : v = x ∨ v = r
  · simpa only [hd, Finset.card_univ, Fintype.card_fin, he, ite_true] using h
  · simpa only [hd, Finset.card_univ, Fintype.card_fin, he, ite_false] using h

omit [DecidableRel G.Adj] in
/-- 可将任意真实根边扩展到对其所有扇叶缺色闭合的有限 Vizing 扇。 -/
theorem exists_closedVizingFan {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k) :
    ∃ S, φ.IsVizingFan S ∧ ∀ ⦃v w : V⦄, v ∈ S →
      ∀ e : (FanRoot G x r).Adj x w, φ.Missing v (φ.colour e) → w ∈ S := by
  classical
  let F := univ.filter φ.IsVizingFan
  have hF : F.Nonempty :=
    ⟨{r}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, IsVizingFan.root⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hfan : φ.IsVizingFan S := (Finset.mem_filter.mp hS).2
  refine ⟨S, hfan, ?_⟩
  intro v w hv e he
  by_contra hw
  have hi : Insert.insert w S ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, IsVizingFan.insert hfan hv hw e he⟩
  have hlt := hmax _ hi
  rw [Finset.card_insert_of_notMem hw] at hlt
  omega

omit [DecidableRel G.Adj] in
/-- 闭扇的总缺色数恰等于扇内已着色的实际中心边数。 -/
theorem IsVizingFan.closed_missing_count {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) {a : Fin k} (ha : φ.Missing x a)
    (hclose : ∀ ⦃v w : V⦄, v ∈ S → ∀ e : (FanRoot G x r).Adj x w,
      φ.Missing v (φ.colour e) → w ∈ S) :
    ∑ v ∈ S, (φ.retainedMissing univ v).card = (S.erase r).card := by
  classical
  let M (v : V) := φ.retainedMissing univ v
  let T := S.erase r
  have hmem (v : V) (a : Fin k) : a ∈ M v ↔ φ.Missing v a := by
    simp [M, retainedMissing]
  have spoke (v : V) (hv : v ∈ T) : (FanRoot G x r).Adj x v :=
    fanRoot_spoke_iff.mpr ⟨hS.adj hxr (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
  let colour (v : {w // w ∈ T}) := φ.colour (spoke v v.property)
  let used := T.attach.image colour
  have hsub : S.biUnion M ⊆ used := by
    intro b hb
    obtain ⟨v, hv, hMb⟩ := Finset.mem_biUnion.mp hb
    have hvb := (hmem _ _).1 hMb
    have hxb : ¬ φ.Missing x b := fun h ↦ hS.no_common_missing_with_centre hxr hG hv h hvb
    obtain ⟨w, e, he⟩ := φ.exists_colour_of_not_missing hxb
    have hw : w ∈ S := hclose hv e (he ▸ hvb)
    have hwT : w ∈ T := Finset.mem_erase.mpr ⟨(fanRoot_spoke_iff.mp e).2, hw⟩
    exact Finset.mem_image.mpr ⟨⟨w, hwT⟩, Finset.mem_attach _ _, he⟩
  have hdj : (↑S : Set V).PairwiseDisjoint M := by
    intro v hv w hw hne
    apply Finset.disjoint_left.mpr
    intro b hb hb'
    exact hS.missing_disjoint hxr hG ha hv hw hne ((hmem _ _).1 hb) ((hmem _ _).1 hb')
  have hs : S.biUnion M = used := by
    apply Finset.Subset.antisymm hsub
    intro b hb
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hv, hm⟩ :=
      hS.spoke_colour_missing (Finset.mem_erase.mp w.property).2 (spoke w w.property)
    exact Finset.mem_biUnion.mpr ⟨v, hv, (hmem _ _).2 hm⟩
  have hinj : Function.Injective colour := by
    intro v w h
    apply Subtype.ext
    by_contra hne
    exact φ.proper (spoke v v.property) (spoke w w.property) hne h
  calc
    ∑ v ∈ S, (M v).card = (S.biUnion M).card := (Finset.card_biUnion hdj).symm
    _ = used.card := congrArg Finset.card hs
    _ = T.attach.card := Finset.card_image_of_injective _ hinj
    _ = T.card := Finset.card_attach

/-- 闭扇的原图度亏与扇的大小给出精确等式。 -/
theorem IsVizingFan.closed_degree_deficit_eq {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) (hmax : ∀ v, G.degree v ≤ k)
    {a : Fin k} (ha : φ.Missing x a)
    (hclose : ∀ ⦃v w : V⦄, v ∈ S → ∀ e : (FanRoot G x r).Adj x w,
      φ.Missing v (φ.colour e) → w ∈ S) :
    (∑ v ∈ S, (k - G.degree v)) + 1 = (S.erase r).card := by
  classical
  calc
    (∑ v ∈ S, (k - G.degree v)) + 1 =
        ∑ v ∈ S, ((k - G.degree v) + if v = r then 1 else 0) := by
      rw [Finset.sum_add_distrib]
      simp [hS.root_mem]
    _ = ∑ v ∈ S, (φ.retainedMissing univ v).card := by
      apply Finset.sum_congr rfl
      intro v hv
      have hvx : v ≠ x := (hS.adj hxr hv).ne.symm
      have hd := φ.degree_add_fanMissing hxr v
      have hcap := hmax v
      by_cases hvr : v = r <;> simp [hvx, hvr] at hd ⊢ <;> omega
    _ = (S.erase r).card := hS.closed_missing_count hxr hG ha hclose

/-- 以 d(v)+1-k 计费，任一闭扇的叶集恰支付两个单位。 -/
theorem IsVizingFan.closed_leaf_charge_eq {x r : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) (hmax : ∀ v, G.degree v ≤ k)
    {a : Fin k} (ha : φ.Missing x a)
    (hclose : ∀ ⦃v w : V⦄, v ∈ S → ∀ e : (FanRoot G x r).Adj x w,
      φ.Missing v (φ.colour e) → w ∈ S) :
    ∑ v ∈ S, ((G.degree v : ℤ) + 1 - (k : ℤ)) = 2 := by
  have h := hS.closed_degree_deficit_eq hxr hG hmax ha hclose
  have hcard := Finset.card_erase_add_one hS.root_mem
  have hterm (v : V) : (G.degree v : ℤ) + 1 - (k : ℤ) =
      1 - ((k - G.degree v : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (hmax v)]
    omega
  calc
    ∑ v ∈ S, ((G.degree v : ℤ) + 1 - (k : ℤ)) =
        (∑ v ∈ S, (1 : ℤ)) - ∑ v ∈ S, ((k - G.degree v : ℕ) : ℤ) := by
      simp only [hterm, Finset.sum_sub_distrib]
    _ = (S.card : ℤ) - ((∑ v ∈ S, (k - G.degree v) : ℕ) : ℤ) := by
      simp [Nat.cast_sum]
    _ = 2 := by omega

/-- 根边两端的缺色不交，从原图得到相邻端点的度和下界。 -/
theorem adj_degree_sum_ge {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) :
    k + 2 ≤ G.degree x + G.degree r := by
  classical
  let MX := φ.retainedMissing univ x
  let MR := φ.retainedMissing univ r
  have hdis : Disjoint MX MR := by
    apply Finset.disjoint_left.mpr
    intro a hxa hra
    have hx : φ.Missing x a := by simpa [MX, retainedMissing] using hxa
    have hr : φ.Missing r a := by simpa [MR, retainedMissing] using hra
    exact hG ⟨φ.restoreEdge a hx hr⟩
  have hc := Finset.card_le_univ (s := MX ∪ MR)
  rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at hc
  have hx := φ.degree_add_fanMissing hxr x
  have hr := φ.degree_add_fanMissing hxr r
  simp only [true_or, ite_true] at hx
  simp only [or_true, ite_true] at hr
  change G.degree x + MX.card = k + 1 at hx
  change G.degree r + MR.card = k + 1 at hr
  omega

/-- Vizing 的邻接引理。根边 x-r 的 x 端至少有 k+1-d(r) 个异于 r 的满度邻点。
只需实际根边可删着色、原图不可用 k 色着色及最大度至多 k。 -/
theorem vizing_adjacency {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k)
    (hxr : G.Adj x r) (hG : ¬ HasKColouring G k) (hmax : ∀ v, G.degree v ≤ k) :
    k + 1 ≤ G.degree r +
      ((G.neighborFinset x).filter (fun v ↦ G.degree v = k ∧ v ≠ r)).card := by
  classical
  let M (v : V) := φ.retainedMissing univ v
  have hmem (v : V) (a : Fin k) : a ∈ M v ↔ φ.Missing v a := by
    simp [M, retainedMissing]
  have hcount (v : V) : G.degree v + (M v).card =
      k + if v = x ∨ v = r then 1 else 0 := φ.degree_add_fanMissing hxr v
  have hx : ∃ a, φ.Missing x a := by
    have hx := hcount x
    simp only [true_or, ite_true] at hx
    have hcap := hmax x
    have hpos : 0 < (M x).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, (hmem _ _).1 ha⟩
  obtain ⟨a, ha⟩ := hx
  obtain ⟨S, hS, hclose⟩ := φ.exists_closedVizingFan
  let T := S.erase r
  have hr : r ∈ S := hS.root_mem
  have spoke (v : V) (hv : v ∈ T) : (FanRoot G x r).Adj x v :=
    fanRoot_spoke_iff.mpr ⟨hS.adj hxr (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1⟩
  have hsum : ∑ v ∈ S, (M v).card ≤ T.card := (hS.closed_missing_count hxr hG ha hclose).le
  have hsplit : ∑ v ∈ S, (M v).card = (M r).card + ∑ v ∈ T, (M v).card := by
    have ht : insert r T = S := Finset.insert_erase hr
    conv_lhs => rw [← ht]
    exact Finset.sum_insert (by simp [T])
  have hroot := hcount r
  simp only [or_true, ite_true] at hroot
  let p (v : V) := G.degree v = k
  have hlow : (T.filter fun v ↦ ¬ p v).card ≤ ∑ v ∈ T, (M v).card := by
    calc
      (T.filter fun v ↦ ¬ p v).card = ∑ _v ∈ T.filter (fun v ↦ ¬ p v), 1 := by simp
      _ ≤ ∑ v ∈ T.filter (fun v ↦ ¬ p v), (M v).card := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hvT, hnot⟩ := Finset.mem_filter.mp hv
        have hvx : v ≠ x := (spoke _ hvT).ne.symm
        have hvr : v ≠ r := (Finset.mem_erase.mp hvT).1
        have h := hcount v
        simp only [hvx, hvr, or_self, ite_false, Nat.add_zero] at h
        have hvdeg := hmax v
        change G.degree v ≠ k at hnot
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpart := Finset.card_filter_add_card_filter_not (s := T) p
  have hfull : (T.filter p).card ≤
      ((G.neighborFinset x).filter (fun v ↦ G.degree v = k ∧ v ≠ r)).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvT, hdeg⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x v).mpr (fanRoot_adj_iff.mp (spoke v hvT)).1,
      hdeg, (Finset.mem_erase.mp hvT).1⟩
  omega

end Main7.ProperEdgeColouring

namespace Main7

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- 有限真实边极小不可色核的满度邻点计数。 -/
theorem EdgeMinimalObstruction.vizing_adjacency {k : ℕ} (hG : EdgeMinimalObstruction G k)
    (hmax : ∀ v, G.degree v ≤ k) {x r : V} (hxr : G.Adj x r) :
    k + 1 ≤ G.degree r +
      ((G.neighborFinset x).filter (fun v ↦ G.degree v = k ∧ v ≠ r)).card := by
  obtain ⟨φ⟩ := hG.colour_delete_edge hxr
  exact φ.vizing_adjacency hxr hG.uncolourable hmax

/-- 真实边极小不可色核的任意相邻端点度和至少为 k+2。 -/
theorem EdgeMinimalObstruction.adj_degree_sum_ge {k : ℕ} (hG : EdgeMinimalObstruction G k)
    {x r : V} (hxr : G.Adj x r) : k + 2 ≤ G.degree x + G.degree r := by
  obtain ⟨φ⟩ := hG.colour_delete_edge hxr
  exact φ.adj_degree_sum_ge hxr hG.uncolourable

/-- 最大度至多 k 的真实边极小不可色核中，每个非孤立点至少有两个满度邻点。 -/
theorem EdgeMinimalObstruction.two_full_neighbours_of_nonisolated {k : ℕ}
    (hG : EdgeMinimalObstruction G k) (hmax : ∀ v, G.degree v ≤ k)
    {x : V} (hx : ∃ r, G.Adj x r) :
    2 ≤ ((G.neighborFinset x).filter (fun v ↦ G.degree v = k)).card := by
  obtain ⟨r, hxr⟩ := hx
  let full := (G.neighborFinset x).filter (fun v ↦ G.degree v = k)
  have hdel : full.erase r =
      (G.neighborFinset x).filter (fun v ↦ G.degree v = k ∧ v ≠ r) := by
    ext v
    simp only [full, Finset.mem_erase, Finset.mem_filter]
    tauto
  have h := hG.vizing_adjacency hmax hxr
  rw [← hdel] at h
  change 2 ≤ full.card
  by_cases hr : G.degree r = k
  · have hrfull : r ∈ full := Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x r).mpr hxr, hr⟩
    have hsize := Finset.card_erase_add_one hrfull
    omega
  · have hcap := hmax r
    have hsize := Finset.card_le_card (Finset.erase_subset r full)
    omega

/-- 七临界图中的 VAL 是一般扇定理的特例。 -/
theorem SevenCritical.vizing_adjacency (hG : SevenCritical G) {x r : V} (hxr : G.Adj x r) :
    8 ≤ G.degree r + ((G.neighborFinset x).filter (fun v ↦ G.degree v = 7 ∧ v ≠ r)).card := by
  obtain ⟨φ⟩ := hG.edge_deletion_seven_colour hxr
  exact φ.vizing_adjacency hxr hG.no_seven_colour hG.max_degree_le

end Main7

