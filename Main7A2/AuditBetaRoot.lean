import Main7.FanAdjacency
open Main7 Main7.ProperEdgeColouring
noncomputable section
namespace Main7A2.AuditBetaPath
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {x y : V} {β : Fin k}

structure BetaTable (G : SimpleGraph V) (x y : V) (β : Fin k) where
  col : ProperEdgeColouring (FanRoot G x y) k
  missX : ∀ a, col.Missing x a ↔ a ≠ β
  missY : ∀ a, col.Missing y a ↔ a = β

private theorem unique_left {P : SimpleGraph V} (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)

private theorem unique_right {P : SimpleGraph V} (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hne
    exact φ.proper f e hne (hf.trans he.symm)
  · exact (hb f hf).elim

theorem root_link (T : BetaTable G x y β) (hG : ¬ HasKColouring G k)
    {a : Fin k} (ha : a ≠ β) : (T.col.twoColour a β).Reachable x y := by
  by_contra h
  have h' : ¬ (T.col.twoColour a β).Reachable y x := fun hh => h hh.symm
  let ψ := T.col.kempeSwap a β y
  have hx : ψ.Missing x a :=
    (T.col.missing_kempeSwap_of_not_reachable a β a y x h').2 ((T.missX a).2 ha)
  have hy : ψ.Missing y a :=
    (T.col.missing_kempeSwap a β a y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact (T.missY β).2 rfl)
  exact hG ⟨ψ.restoreEdge a hx hy⟩

theorem swap_away (T : BetaTable G x y β) (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    {a : Fin k} (ha : a ≠ β)
    (hz : (T.col.Missing z a ∧ ¬ T.col.Missing z β) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z β)) :
    ∃ U : BetaTable G x y β,
      (∀ v (e : (FanRoot G x y).Adj y v), U.col.colour e = T.col.colour e) ∧
      (∀ c, U.col.Missing z c ↔ T.col.Missing z (Equiv.swap a β c)) ∧
      (∀ v (e : (FanRoot G x y).Adj z v),
        U.col.colour e = Equiv.swap a β (T.col.colour e)) := by
  have hx := unique_left T.col ((T.missX a).2 ha)
    (fun h => ((T.missX β).1 h) rfl)
  have hy := unique_right T.col (fun h => ha ((T.missY a).1 h))
    ((T.missY β).2 rfl)
  have hz' : ∃! w, (T.col.twoColour a β).Adj z w := by
    rcases hz with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact unique_left T.col h1 h2
    · exact unique_right T.col h1 h2
  have hlink := root_link T hG ha
  have hsep := T.col.three_kempe_ends_separate hxy hzx.symm hzy.symm hx hy hz' hlink
  have hzx' : ¬ (T.col.twoColour a β).Reachable z x := fun h => hsep h.symm
  have hzy' : ¬ (T.col.twoColour a β).Reachable z y := fun h => hzx' (h.trans hlink.symm)
  let U : BetaTable G x y β :=
    ⟨T.col.kempeSwap a β z,
      fun c => (T.col.missing_kempeSwap_of_not_reachable a β c z x hzx').trans (T.missX c),
      fun c => (T.col.missing_kempeSwap_of_not_reachable a β c z y hzy').trans (T.missY c)⟩
  exact ⟨U,fun _ e => T.col.kempeSwap_colour_of_not_reachable a β e hzy',
    fun c => T.col.missing_kempeSwap a β c z z SimpleGraph.Reachable.rfl,
    fun _ e => T.col.kempeSwap_colour_of_reachable a β e SimpleGraph.Reachable.rfl⟩

private theorem same_neighbour {P : SimpleGraph V} (φ : ProperEdgeColouring P k)
    {u v w : V} (e : P.Adj u v) (f : P.Adj u w)
    (he : φ.colour e = φ.colour f) : v = w := by
  by_contra h
  exact φ.proper e f h he

theorem two_edge_obstruction (T : BetaTable G x y β) (hG : ¬ HasKColouring G k)
    {w z : V} (hxy : x ≠ y) (hxw : x ≠ w) (hxz : x ≠ z)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w)
    (hf : T.col.colour f = β) (hm : T.col.Missing z (T.col.colour e)) : False := by
  let c := T.col.colour e
  have hc : c ≠ β := (T.missY β).2 rfl e
  let H := T.col.twoColour c β
  have hclosed {u v : V} (hu : u = y ∨ u = w ∨ u = z) (h : H.Adj u v) :
      v = y ∨ v = w ∨ v = z := by
    rcases hu with rfl | rfl | rfl
    · rcases h with ⟨d,hd | hd⟩
      · exact .inr (.inl (same_neighbour T.col d e hd))
      · exact (((T.missY β).2 rfl) d hd).elim
    · rcases h with ⟨d,hd | hd⟩
      · exact .inl (same_neighbour T.col d e.symm
          (hd.trans (T.col.symmetric e)))
      · exact .inr (.inr (same_neighbour T.col d f.symm
          (hd.trans (hf.symm.trans (T.col.symmetric f)))))
    · rcases h with ⟨d,hd | hd⟩
      · exact (hm d hd).elim
      · exact .inr (.inl (same_neighbour T.col d f (hd.trans hf.symm)))
  have reachable_closed {v : V} (hv : Relation.ReflTransGen H.Adj y v) :
      v = y ∨ v = w ∨ v = z := by
    induction hv with
    | refl => exact .inl rfl
    | tail _ edge ih => exact hclosed ih edge
  have hmem := reachable_closed ((H.reachable_iff_reflTransGen y x).1 (root_link T hG hc).symm)
  exact hmem.elim hxy (fun h => h.elim hxw hxz)

end Main7A2.AuditBetaPath
#print axioms Main7A2.AuditBetaPath.root_link
#print axioms Main7A2.AuditBetaPath.swap_away
#print axioms Main7A2.AuditBetaPath.two_edge_obstruction
