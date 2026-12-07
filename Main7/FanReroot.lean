import Main7.FanAdjacency

namespace Main7

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

private theorem fanRoot_leaf_iff {x r v : V} :
    (FanRoot G x r).Adj r v ↔ G.Adj r v ∧ v ≠ x := by
  have he : FanRoot G x r = FanRoot G r x := by
    simp only [FanRoot, Sym2.eq_swap (a := x) (b := r)]
  rw [he, fanRoot_spoke_iff]

namespace ProperEdgeColouring

private theorem FanMove.missing_at_new_leaf {x r z : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k}
    (hm : φ.FanMove ψ) (e : (FanRoot G x r).Adj x z) : ψ.Missing z (φ.colour e) := by
  intro v h hcol
  have hold : (FanRoot G x r).Adj z v :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp h).1 e.ne.symm (fanRoot_spoke_iff.mp e).2
  have hvx := (fanRoot_leaf_iff.mp h).2
  apply φ.proper hold e.symm hvx
  exact (hm.colour_kept hold h).symm.trans (hcol.trans (φ.symmetric e))

private theorem FanMove.keeps_old_leaf_missing {x r z : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k}
    (hm : φ.FanMove ψ) (e : (FanRoot G x r).Adj x z)
    (hfill : ∀ h : (FanRoot G x z).Adj x r, ψ.colour h = φ.colour e)
    {a : Fin k} (ha : φ.Missing r a) (hne : a ≠ φ.colour e) : ψ.Missing r a := by
  intro v h hcol
  by_cases hx : v = x
  · subst v
    rw [ψ.symmetric h, hfill h.symm] at hcol
    exact hne hcol.symm
  · have hold : (FanRoot G x r).Adj r v := fanRoot_leaf_iff.mpr ⟨(fanRoot_adj_iff.mp h).1, hx⟩
    exact ha hold ((hm.colour_kept hold h).symm.trans hcol)

variable [DecidableEq V]

/-- 迁到可直接补根的扇叶时，可以重建旧扇的所有分支。 -/
theorem FanMove.rebuild_fan {x r z : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k} (hm : φ.FanMove ψ)
    (hxr : G.Adj x r) (e : (FanRoot G x r).Adj x z)
    (hfill : ∀ h : (FanRoot G x z).Adj x r, ψ.colour h = φ.colour e)
    {S : Finset V} (hS : φ.IsVizingFan S) : ψ.IsVizingFan (insert z S) := by
  have hzr : z ≠ r := (fanRoot_spoke_iff.mp e).2
  induction hS with
  | root =>
    have e' : (FanRoot G x z).Adj x r := fanRoot_spoke_iff.mpr ⟨hxr, hzr.symm⟩
    have hm' : ψ.Missing z (ψ.colour e') := by
      rw [hfill e']
      exact hm.missing_at_new_leaf e
    have hnew : ψ.IsVizingFan (insert r ({z} : Finset V)) :=
      IsVizingFan.insert IsVizingFan.root (by simp) (by simpa using hzr.symm) e' hm'
    have hset : insert z ({r} : Finset V) = insert r ({z} : Finset V) := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_comm
    rw [hset]
    exact hnew
  | @insert S v w hS hv hw ex hmissing ih =>
    by_cases hwz : w = z
    · subst w
      simpa only [Finset.insert_idem] using ih
    · have e' : (FanRoot G x z).Adj x w :=
        fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp ex).1, hwz⟩
      have hm' : ψ.Missing v (ψ.colour e') := by
        rw [hm.colour_kept ex e']
        by_cases hvr : v = r
        · subst v
          exact hm.keeps_old_leaf_missing e hfill hmissing (φ.proper ex e hwz)
        · exact hm.missing_away (hS.adj hxr hv).ne.symm hvr hmissing
      have hw' : w ∉ (insert z S : Finset V) :=
        fun hh ↦ (Finset.mem_insert.mp hh).elim hwz hw
      have hnew : ψ.IsVizingFan (insert w (insert z S)) :=
        IsVizingFan.insert ih (Finset.mem_insert_of_mem hv) hw' e' hm'
      simpa only [Finset.insert_comm] using hnew

/-- 迁到扇中的直接下一叶时，顶点集保持不变。 -/
theorem IsVizingFan.exists_move_preserving_fan {x r z : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) (hz : z ∈ S) (e : (FanRoot G x r).Adj x z)
    (hr : φ.Missing r (φ.colour e)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x z) k, ψ.IsVizingFan S ∧ φ.FanMove ψ := by
  obtain ⟨ψ, hm, hcol⟩ := φ.exists_fanMove hxr e hr
  exact ⟨ψ, by simpa only [Finset.insert_eq_of_mem hz] using hm.rebuild_fan hxr e hcol hS, hm⟩

omit [DecidableEq V] in
private theorem FanMove.reverse {x r z : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k} (hm : φ.FanMove ψ) : ψ.FanMove φ where
  colour_kept := fun h e ↦ (hm.colour_kept e h).symm
  missing_centre := fun a ↦ (hm.missing_centre a).symm
  missing_away := by
    intro v hvx hvz a hmissing w h
    have h' : (FanRoot G x z).Adj v w := fanRoot_adj_of_ne (fanRoot_adj_iff.mp h).1 hvx hvz
    rw [← hm.colour_kept h h']
    exact hmissing h'

/-- 根移动在同一扇叶集中只把一个缺色从旧根转交给新根。 -/
theorem FanMove.some_leaf_missing_iff {x r z : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k} (hm : φ.FanMove ψ)
    (hxr : G.Adj x r) (e : (FanRoot G x r).Adj x z)
    (hfill : ∀ h : (FanRoot G x z).Adj x r, ψ.colour h = φ.colour e)
    (hr : φ.Missing r (φ.colour e))
    {S : Finset V} (hS : φ.IsVizingFan S) (hz : z ∈ S) (a : Fin k) :
    (∃ v ∈ S, ψ.Missing v a) ↔ ∃ v ∈ S, φ.Missing v a := by
  have er : (FanRoot G x z).Adj x r :=
    fanRoot_spoke_iff.mpr ⟨hxr, (fanRoot_spoke_iff.mp e).2.symm⟩
  have hrev (ez : (FanRoot G x r).Adj x z) : φ.colour ez = ψ.colour er :=
    (hfill er).symm
  constructor
  · rintro ⟨v, hv, hmissing⟩
    by_cases hvz : v = z
    · subst v
      by_cases hc : a = φ.colour e
      · exact ⟨r, hS.root_mem, hc.symm ▸ hr⟩
      · exact ⟨z, hz, hm.reverse.keeps_old_leaf_missing er hrev hmissing
          (by rw [hfill er]; exact hc)⟩
    · exact ⟨v, hv, hm.reverse.missing_away (hS.adj hxr hv).ne.symm hvz hmissing⟩
  · rintro ⟨v, hv, hmissing⟩
    by_cases hvr : v = r
    · subst v
      by_cases hc : a = φ.colour e
      · exact ⟨z, hz, hc.symm ▸ hm.missing_at_new_leaf e⟩
      · exact ⟨r, hS.root_mem, hm.keeps_old_leaf_missing e hfill hmissing hc⟩
    · exact ⟨v, hv, hm.missing_away (hS.adj hxr hv).ne.symm hvr hmissing⟩

/-- 每种扇叶缺色所对应的有色中心边的另一端也在扇中。 -/
def FanClosed {x r : V} (φ : ProperEdgeColouring (FanRoot G x r) k) (S : Finset V) : Prop :=
  ∀ ⦃v w : V⦄, v ∈ S → ∀ e : (FanRoot G x r).Adj x w, φ.Missing v (φ.colour e) → w ∈ S

/-- 在扇内直接迁根不破坏扇的闭合性。 -/
theorem FanMove.keeps_closure {x r z : V} {φ : ProperEdgeColouring (FanRoot G x r) k}
    {ψ : ProperEdgeColouring (FanRoot G x z) k} (hm : φ.FanMove ψ)
    (hxr : G.Adj x r) (e : (FanRoot G x r).Adj x z)
    (hfill : ∀ h : (FanRoot G x z).Adj x r, ψ.colour h = φ.colour e)
    (hr : φ.Missing r (φ.colour e))
    {S : Finset V} (hS : φ.IsVizingFan S) (hz : z ∈ S) (hclosed : φ.FanClosed S) :
    ψ.FanClosed S := by
  intro v w hv ew ha
  by_cases hw : w ∈ S
  · exact hw
  · have hwr : w ≠ r := fun he ↦ hw (he.symm ▸ hS.root_mem)
    have ew' : (FanRoot G x r).Adj x w := fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp ew).1, hwr⟩
    obtain ⟨t, ht, hmissing⟩ :=
      (hm.some_leaf_missing_iff hxr e hfill hr hS hz _).1 ⟨v, hv, ha⟩
    rw [hm.colour_kept ew' ew] at hmissing
    exact hclosed ht ew' hmissing

private theorem IsVizingFan.reroot_along_route {x r t : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) {L : List V} (hroute : φ.FanRoute r L t) (hnd : (r :: L).Nodup)
    (hsub : ∀ v ∈ r :: L, v ∈ S) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x t) k,
      ψ.IsVizingFan S ∧
      (∀ a, ψ.Missing x a ↔ φ.Missing x a) ∧
      (∀ a, (∃ v ∈ S, ψ.Missing v a) ↔ ∃ v ∈ S, φ.Missing v a) ∧
      (φ.FanClosed S → ψ.FanClosed S) := by
  induction L generalizing r φ with
  | nil =>
    cases hroute
    exact ⟨φ, hS, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, id⟩
  | cons z L ih =>
    cases hroute with
    | cons e hr hroute =>
      obtain ⟨ρ, hm, hfill⟩ := φ.exists_fanMove hxr e hr
      have hzS : z ∈ S := hsub z (by simp)
      have hρ : ρ.IsVizingFan S := by
        simpa only [Finset.insert_eq_of_mem hzS] using hm.rebuild_fan hxr e hfill hS
      obtain ⟨hrn, hnd'⟩ := List.nodup_cons.mp hnd
      have hrL : r ∉ L := fun hv ↦ hrn (List.mem_cons_of_mem _ hv)
      have hzL := (List.nodup_cons.mp hnd').1
      have hroute' := hm.keep_fanRoute hroute e.ne.symm (fanRoot_spoke_iff.mp e).2 hrL hzL
      obtain ⟨ψ, hψ, hxψ, huψ, hcψ⟩ :=
        ih hρ (fanRoot_adj_iff.mp e).1 hroute' hnd'
          (fun v hv ↦ hsub v (List.mem_cons_of_mem _ hv))
      refine ⟨ψ, hψ, fun a ↦ (hxψ a).trans (hm.missing_centre a), ?_, ?_⟩
      · exact fun a ↦ (huψ a).trans (hm.some_leaf_missing_iff hxr e hfill hr hS hzS a)
      · exact fun hc ↦ hcψ (hm.keeps_closure hxr e hfill hr hS hzS hc)

/-- 任一扇叶都可作为新空边端点。原扇叶集、中心缺色、扇叶缺色并集和闭合性保持。 -/
theorem IsVizingFan.exists_reroot {x r t : V}
    {φ : ProperEdgeColouring (FanRoot G x r) k} {S : Finset V} (hS : φ.IsVizingFan S)
    (hxr : G.Adj x r) (ht : t ∈ S) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x t) k,
      ψ.IsVizingFan S ∧
      (∀ a, ψ.Missing x a ↔ φ.Missing x a) ∧
      (∀ a, (∃ v ∈ S, ψ.Missing v a) ↔ ∃ v ∈ S, φ.Missing v a) ∧
      (φ.FanClosed S → ψ.FanClosed S) := by
  obtain ⟨L, hroute, hnd, hsub⟩ := hS.route ht
  exact hS.reroot_along_route hxr hroute hnd hsub

end ProperEdgeColouring

end Main7

