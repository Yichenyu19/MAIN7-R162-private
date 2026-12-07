import Main7A2.R23CLongGateClosed
import Main7A2.NearOrbitPhysicalSlots

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}

/-- Arbitrarily many actual remote stars can be preserved while a shared
missing colour is promoted to the opposite root. No degree assumption. -/
theorem promote_missing_preserve_stars (hG : ¬ HasKColouring G k)
    (hxy : G.Adj x y) (φ : ProperEdgeColouring (FanRoot G x y) k)
    {a b : Fin k} (hxa : φ.Missing x a) (hyb : φ.Missing y b)
    (S : Set V) (hS : ∀ z ∈ S, z ≠ x ∧ z ≠ y ∧ φ.Missing z a) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) k,
      ψ.Missing y a ∧
      (∀ z ∈ S, ∀ c, ψ.Missing z c ↔ φ.Missing z c) ∧
      (∀ z ∈ S, ∀ v (e : (FanRoot G x y).Adj z v), ψ.colour e = φ.colour e) := by
  classical
  have hxb : ¬ φ.Missing x b := fun h => hG ⟨φ.restoreEdge b h hyb⟩
  have hya : ¬ φ.Missing y a := fun h => hG ⟨φ.restoreEdge a hxa h⟩
  have hl := φ.reachable_missing_of_uncolourable hG a b hxa hyb
  have sep (z : V) (hz : z ∈ S) :
      ¬ (φ.twoColour a b).Reachable x z := by
    obtain ⟨hzx,hzy,hm⟩ := hS z hz
    by_cases hb : φ.Missing z b
    · intro h
      exact hzx (NearOrbit.isolated_of_two_missing φ hm hb h.symm).symm
    · exact φ.three_kempe_ends_separate hxy.ne hzx.symm hzy.symm
        (NearOrbit.endpoint_of_missing_present φ hxa hxb)
        (NearOrbit.endpoint_of_present_missing φ hya hyb)
        (NearOrbit.endpoint_of_missing_present φ hm hb) hl
  let ψ := φ.kempeSwap a b x
  exact ⟨ψ,(φ.missing_kempeSwap a b a x y hl).2
    (by rw [Equiv.swap_apply_left]; exact hyb),
    fun z hz c => φ.missing_kempeSwap_of_not_reachable a b c x z (sep z hz),
    fun z hz _ e => φ.kempeSwap_colour_of_not_reachable a b e (sep z hz)⟩

end Main7A2
#print axioms Main7A2.promote_missing_preserve_stars
