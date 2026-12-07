import Main7A2.AuditBetaRoot
import Main7A2.CLMZFiveNetCharge

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {x y : V}

namespace TightPalette

/-- Both actual root palettes are fixed, complementary sets.
Unlike BetaTable, either part may have more than one colour. -/
structure Table (G : SimpleGraph V) (x y : V) (k : ℕ) (A : Finset (Fin k)) where
  col : ProperEdgeColouring (FanRoot G x y) k
  missX : ∀ c, col.Missing x c ↔ c ∈ A
  missY : ∀ c, col.Missing y c ↔ c ∉ A

variable {A : Finset (Fin k)}

theorem exists_table [DecidableEq V] [DecidableRel G.Adj]
    (hG : ¬ HasKColouring G k) (e : G.Adj x y)
    (ht : G.degree x + G.degree y = k + 2)
    (φ : ProperEdgeColouring (FanRoot G x y) k) :
    ∃ A : Finset (Fin k), ∃ T : Table G x y k A, T.col = φ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ y
  have hX (c : Fin k) : c ∈ A ↔ φ.Missing x c := by simp [A,ProperEdgeColouring.retainedMissing]
  have hY (c : Fin k) : c ∈ B ↔ φ.Missing y c := by simp [B,ProperEdgeColouring.retainedMissing]
  have ha := φ.degree_add_fanMissing e x
  have hb := φ.degree_add_fanMissing e y
  simp only [true_or,ite_true] at ha
  simp only [or_true,ite_true] at hb
  change G.degree x + A.card = k+1 at ha
  change G.degree y + B.card = k+1 at hb
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c hc hcb
    exact hG ⟨φ.restoreEdge c ((hX c).1 hc) ((hY c).1 hcb)⟩
  have hu : A ∪ B = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [card_union_of_disjoint hd,card_univ,Fintype.card_fin]
    omega
  refine ⟨A,⟨φ,fun c => (hX c).symm,?_⟩,rfl⟩
  intro c
  rw [← hY c]
  have hc : c ∈ A ∪ B := by rw [hu]; exact mem_univ _
  exact ⟨fun hB hA => Finset.disjoint_left.mp hd hA hB,
    fun hn => (mem_union.mp hc).resolve_left hn⟩

private theorem unique_left {P : SimpleGraph V} (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : φ.Missing v a) (hb : ¬ φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing hb
  refine ⟨w,⟨e,.inr he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · exact (ha f hf).elim
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)

private theorem unique_right {P : SimpleGraph V} (φ : ProperEdgeColouring P k)
    {a b : Fin k} {v : V} (ha : ¬ φ.Missing v a) (hb : φ.Missing v b) :
    ∃! w, (φ.twoColour a b).Adj v w := by
  obtain ⟨w,e,he⟩ := φ.exists_colour_of_not_missing ha
  refine ⟨w,⟨e,.inl he⟩,?_⟩
  rintro u ⟨f,hf | hf⟩
  · by_contra hn
    exact φ.proper f e hn (hf.trans he.symm)
  · exact (hb f hf).elim

theorem root_link (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    {a b : Fin k} (ha : a ∈ A) (hb : b ∉ A) :
    (T.col.twoColour a b).Reachable x y := by
  by_contra h
  have h' : ¬ (T.col.twoColour a b).Reachable y x := fun hh => h hh.symm
  let ψ := T.col.kempeSwap a b y
  have hx : ψ.Missing x a :=
    (T.col.missing_kempeSwap_of_not_reachable a b a y x h').2 ((T.missX a).2 ha)
  have hy : ψ.Missing y a :=
    (T.col.missing_kempeSwap a b a y y SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact (T.missY b).2 hb)
  exact hG ⟨ψ.restoreEdge a hx hy⟩

theorem swap_away (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hxy : x ≠ y) {z : V} (hzx : z ≠ x) (hzy : z ≠ y)
    {a b : Fin k} (ha : a ∈ A) (hb : b ∉ A)
    (hz : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z b)) :
    ∃ U : Table G x y k A,
      (∀ v (e : (FanRoot G x y).Adj y v), U.col.colour e = T.col.colour e) ∧
      (∀ c, U.col.Missing z c ↔ T.col.Missing z (Equiv.swap a b c)) ∧
      (∀ v (e : (FanRoot G x y).Adj z v),
        U.col.colour e = Equiv.swap a b (T.col.colour e)) := by
  have hx := unique_left T.col ((T.missX a).2 ha) (fun h => hb ((T.missX b).1 h))
  have hy := unique_right T.col (fun h => ((T.missY a).1 h) ha) ((T.missY b).2 hb)
  have hz' : ∃! w, (T.col.twoColour a b).Adj z w := by
    rcases hz with h | h
    · exact unique_left T.col h.1 h.2
    · exact unique_right T.col h.1 h.2
  have hlink := root_link T hG ha hb
  have hsep := T.col.three_kempe_ends_separate hxy hzx.symm hzy.symm hx hy hz' hlink
  have hzx' : ¬ (T.col.twoColour a b).Reachable z x := fun h => hsep h.symm
  have hzy' : ¬ (T.col.twoColour a b).Reachable z y := fun h => hzx' (h.trans hlink.symm)
  let U : Table G x y k A :=
    ⟨T.col.kempeSwap a b z,
      fun c => (T.col.missing_kempeSwap_of_not_reachable a b c z x hzx').trans (T.missX c),
      fun c => (T.col.missing_kempeSwap_of_not_reachable a b c z y hzy').trans (T.missY c)⟩
  exact ⟨U,fun _ e => T.col.kempeSwap_colour_of_not_reachable a b e hzy',
    fun c => T.col.missing_kempeSwap a b c z z SimpleGraph.Reachable.rfl,
    fun _ e => T.col.kempeSwap_colour_of_reachable a b e SimpleGraph.Reachable.rfl⟩

theorem stem_mem (T : Table G x y k A) {w : V}
    (e : (FanRoot G x y).Adj y w) : T.col.colour e ∈ A := by
  classical
  by_contra h
  exact (T.missY _).2 h e rfl

/-- A two-edge alternating path would give a third endpoint to the
root component. No extra assumption about the rest of the graph. -/
theorem two_edge_obstruction (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    {w z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e : (FanRoot G x y).Adj y w) (f : (FanRoot G x y).Adj z w)
    {a b : Fin k} (he : T.col.colour e = a) (hf : T.col.colour f = b)
    (ha : a ∈ A) (hb : b ∉ A) (hm : T.col.Missing z a) : False := by
  have hx := unique_left T.col ((T.missX a).2 ha) (fun h => hb ((T.missX b).1 h))
  have hy := unique_right T.col (fun h => ((T.missY a).1 h) ha) ((T.missY b).2 hb)
  have hz := unique_left T.col hm (fun h => h f hf)
  have hlink := root_link T hG ha hb
  have hsep := T.col.three_kempe_ends_separate hxy hxz hyz hx hy hz hlink
  have h1 : (T.col.twoColour a b).Adj y w := ⟨e,.inl he⟩
  have h2 : (T.col.twoColour a b).Adj z w := ⟨f,.inr hf⟩
  exact hsep (hlink.trans (h1.reachable.trans h2.reachable.symm))

end TightPalette
end Main7A2
