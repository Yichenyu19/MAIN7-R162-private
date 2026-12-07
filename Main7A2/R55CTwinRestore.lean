import Main7A2.R55CK45Entry
import Main7A2.AuditR78R66DoubleStarRestore

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The physical two-star restoration endpoint in A2 Appendix C.
Once each row has two available distinct colours and the orientation
is injective on each owner, the original graph is seven-colourable.
No additional palette or extension hypothesis is hidden. -/
theorem r55c_restore_twin_rows {x y s : V}
    (ex : G.Adj x s) (ey : G.Adj y s) (hind : ¬ G.Adj x y)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    (a b : V → Fin 7)
    (ha : ∀ v, G.Adj x v → φ.Missing v (a v))
    (hb : ∀ v, G.Adj y v → φ.Missing v (b v))
    (haI : ∀ v w, G.Adj x v → G.Adj x w → v ≠ w → a v ≠ a w)
    (hbI : ∀ v w, G.Adj y v → G.Adj y w → v ≠ w → b v ≠ b w)
    (hab : ∀ v, G.Adj x v → G.Adj y v → a v ≠ b v) :
    HasKColouring G 7 := by
  classical
  let T : DoubleStarTable G x y s :=
    ⟨φ,a,b,fun v e _ => ha v e,hb,
      fun v w ev ew _ _ h => haI v w ev ew h,hbI,
      fun v ev ew _ => hab v ev ew⟩
  apply T.restore ex ey hind (a s) (ha s ex) ?_ (hab s ex ey)
  intro hm
  obtain ⟨v,hv,he⟩ := mem_image.mp hm
  exact haI v s ((G.mem_neighborFinset x v).1 (mem_erase.mp hv).2)
    ex (mem_erase.mp hv).1 he

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r55c_restore_twin_rows
