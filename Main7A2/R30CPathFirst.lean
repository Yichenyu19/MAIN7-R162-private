import Main7A2.R29CForkFanMove

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} {G : SimpleGraph V} {k : ℕ}
variable {x y u : V} {a : Fin k}

/-- A single path migration with the root order reversed, exposing only
the exact properties required for a subsequent migration. -/
structure PathFirst (x y u : V)
    (φ : ProperEdgeColouring (FanRoot G x y) k) (a : Fin k) where
  col : ProperEdgeColouring (FanRoot G u y) k
  fill : ∀ e : (FanRoot G u y).Adj x y, col.colour e = a
  new_missing : col.Missing u a
  centre : ∀ q, col.Missing y q ↔ φ.Missing y q
  old_leaf : ∀ q, q ≠ a → φ.Missing x q → col.Missing x q
  away : ∀ v, v ≠ x → v ≠ y → ∀ q, φ.Missing v q → col.Missing v q
  kept : ∀ {v w : V} (e : (FanRoot G x y).Adj v w)
    (f : (FanRoot G u y).Adj v w), col.colour f = φ.colour e

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2000 in
theorem exists_path_first (φ : ProperEdgeColouring (FanRoot G x y) k)
    (hxy : G.Adj x y) (e : (FanRoot G x y).Adj y u)
    (ha : φ.colour e = a) (hx : φ.Missing x a) :
    Nonempty (PathFirst x y u φ a) := by
  let ρ : ProperEdgeColouring (FanRoot G y x) k := flipRoot (G:=G) (x:=x) (y:=y) φ
  have e' : (FanRoot G y x).Adj y u := fanRoot_flip_le (G:=G) (x:=y) (y:=x) e
  have he : ρ.colour e' = a := ha
  have hm : ρ.Missing x (ρ.colour e') := by
    rw [he]
    exact (flipRoot_missing (G:=G) (x:=x) (y:=y) φ x a).2 hx
  obtain ⟨ψ,mv,hfill⟩ := ρ.exists_fanMove (x:=y) (y:=x) (z:=u) hxy.symm e' hm
  let χ : ProperEdgeColouring (FanRoot G u y) k := flipRoot (G:=G) (x:=y) (y:=u) ψ
  refine ⟨⟨χ,?_,?_,?_,?_,?_,?_⟩⟩
  · intro f
    have f' : (FanRoot G y u).Adj y x := fanRoot_flip_le (G:=G) (x:=y) (y:=u) f.symm
    change ψ.colour f'.symm = a
    exact (ψ.symmetric f').symm.trans ((hfill f').trans he)
  · exact (flipRoot_missing (G:=G) (x:=y) (y:=u) ψ u a).2 (he ▸ AuditMigration.new_leaf_missing mv e')
  · intro q
    exact (flipRoot_missing (G:=G) (x:=y) (y:=u) ψ y q).trans ((mv.missing_centre q).trans (flipRoot_missing (G:=G) (x:=x) (y:=y) φ y q))
  · intro q hq h
    exact (flipRoot_missing (G:=G) (x:=y) (y:=u) ψ x q).2
      (fanMove_old_leaf_missing_other mv e' hfill (fun h' => hq (h'.trans he))
        ((flipRoot_missing (G:=G) (x:=x) (y:=y) φ x q).2 h))
  · intro v hvx hvy q h
    exact (flipRoot_missing (G:=G) (x:=y) (y:=u) ψ v q).2 (mv.missing_away hvy hvx ((flipRoot_missing (G:=G) (x:=x) (y:=y) φ v q).2 h))
  · intro v w f g
    exact mv.colour_kept (fanRoot_flip_le (x:=y) (y:=x) f)
      (fanRoot_flip_le (x:=y) (y:=u) g)

end Main7A2
#print axioms Main7A2.exists_path_first
