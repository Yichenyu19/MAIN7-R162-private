import Main7A2.R30CPathFirst

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y u s : V} {a d : Fin k}

structure PathSecond (u y s : V)
    (φ : ProperEdgeColouring (FanRoot G u y) k) (d : Fin k) where
  col : ProperEdgeColouring (FanRoot G u s) k
  fill : ∀ e : (FanRoot G u s).Adj y u, col.colour e = d
  new_missing : col.Missing s d
  centre : ∀ q, col.Missing u q ↔ φ.Missing u q
  away : ∀ v, v ≠ u → v ≠ y → ∀ q, φ.Missing v q → col.Missing v q
  kept : ∀ {v w : V} (e : (FanRoot G u y).Adj v w)
    (f : (FanRoot G u s).Adj v w), col.colour f = φ.colour e

theorem exists_path_second (φ : ProperEdgeColouring (FanRoot G u y) k)
    (huy : G.Adj u y) (e : (FanRoot G u y).Adj u s)
    (hd : φ.colour e = d) (hy : φ.Missing y d) :
    Nonempty (PathSecond u y s φ d) := by
  have hm : φ.Missing y (φ.colour e) := hd.symm ▸ hy
  obtain ⟨ψ,mv,hfill⟩ := φ.exists_fanMove huy e hm
  exact ⟨⟨ψ,fun f => (ψ.symmetric f).trans ((hfill f.symm).trans hd),
    hd ▸ AuditMigration.new_leaf_missing mv e,
    mv.missing_centre,fun v hvu hvy q h => mv.missing_away hvu hvy h,
    fun e f => mv.colour_kept e f⟩⟩

/-- Compose the two independently certified moves using their abstract
interfaces, so no concrete colour-table implementation is unfolded. -/
structure PathResult (x y u s : V)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (a d : Fin k) where
  col : ProperEdgeColouring (FanRoot G u s) k
  filled_xy : ∀ e : (FanRoot G u s).Adj x y, col.colour e = a
  filled_yu : ∀ e : (FanRoot G u s).Adj y u, col.colour e = d
  missing_u : col.Missing u a
  missing_s : col.Missing s d
  old_leaf : ∀ q, q ≠ a → φ.Missing x q → col.Missing x q
  keep_missing : ∀ v, v ≠ x → v ≠ y → v ≠ u → ∀ q,
    φ.Missing v q → col.Missing v q
  keep_colour : ∀ {v w : V} (e : (FanRoot G x y).Adj v w)
    (f : (FanRoot G u s).Adj v w), s(v,w) ≠ s(y,u) → col.colour f = φ.colour e

theorem exists_path_result (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hxy : G.Adj x y) (eyu : (FanRoot G x y).Adj y u)
    (eus : (FanRoot G x y).Adj u s)
    (hxu : x ≠ u) (hys : y ≠ s)
    (ha : φ.colour eyu = a) (hd : φ.colour eus = d)
    (hxa : φ.Missing x a) (hyd : φ.Missing y d) :
    Nonempty (PathResult x y u s φ a d) := by
  obtain ⟨A⟩ := exists_path_first φ hxy eyu ha hxa
  have e : (FanRoot G u y).Adj u s :=
    fanRoot_spoke_iff.mpr ⟨(fanRoot_adj_iff.mp eus).1,hys.symm⟩
  have hd' : A.col.colour e = d := (A.kept eus e).trans hd
  obtain ⟨B⟩ := exists_path_second A.col (fanRoot_adj_iff.mp eyu).1.symm
    e hd' ((A.centre d).2 hyd)
  refine ⟨⟨B.col,?_,B.fill,(B.centre a).2 A.new_missing,B.new_missing,?_,?_,?_⟩⟩
  · intro f
    have f' : (FanRoot G u y).Adj x y := fanRoot_adj_of_ne hxy hxu hxy.ne
    exact (B.kept f' f).trans (A.fill f')
  · intro q hq h
    exact B.away x hxu hxy.ne q (A.old_leaf q hq h)
  · intro v hvx hvy hvu q h
    exact B.away v hvu hvy q (A.away v hvx hvy q h)
  · intro v w e f hn
    have g : (FanRoot G u y).Adj v w :=
      fanRoot_adj_iff.mpr ⟨(fanRoot_adj_iff.mp e).1,fun h => hn (h.trans Sym2.eq_swap)⟩
    exact (B.kept g f).trans (A.kept e g)

end Main7A2
#print axioms Main7A2.exists_path_second
#print axioms Main7A2.exists_path_result
