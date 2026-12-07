import Main7A2.R55CTwinRestore
import Main7A2.R55COrientationClosed

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A2 Appendix C: a two-colour missing list at each common row
with frequency at most two suffices for physical restoration. -/
theorem r55c_restore_twin_frequency {x y s : V} {Y : Finset V}
    (ex : G.Adj x s) (ey : G.Adj y s) (hind : ¬ G.Adj x y)
    (hx : G.neighborFinset x = Y) (hy : G.neighborFinset y = Y)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    (L : ↥Y → Finset (Fin 7)) (hrow : ∀ i, (L i).card = 2)
    (hmissing : ∀ (i : ↥Y) c, c ∈ L i → φ.Missing (i : V) c)
    (hfreq : ∀ c, (RowOrientation.occurs L c).card ≤ 2) :
    HasKColouring G 7 := by
  classical
  obtain ⟨a,b,haI,hbI,hlabels⟩ := RowOrientation.orient_two_rows L hrow hfreq
  let ax (v : V) : Fin 7 := if h : v ∈ Y then a ⟨v,h⟩ else 0
  let bx (v : V) : Fin 7 := if h : v ∈ Y then b ⟨v,h⟩ else 0
  have mx (v : V) (e : G.Adj x v) : v ∈ Y := hx ▸ (G.mem_neighborFinset x v).2 e
  have my (v : V) (e : G.Adj y v) : v ∈ Y := hy ▸ (G.mem_neighborFinset y v).2 e
  have ma (i : ↥Y) : a i ∈ L i := by rw [(hlabels i).1]; simp
  have mb (i : ↥Y) : b i ∈ L i := by rw [(hlabels i).1]; simp
  apply r55c_restore_twin_rows ex ey hind φ ax bx
  · intro v ev
    simpa [ax,mx v ev] using hmissing ⟨v,mx v ev⟩ _ (ma ⟨v,mx v ev⟩)
  · intro v ev
    simpa [bx,my v ev] using hmissing ⟨v,my v ev⟩ _ (mb ⟨v,my v ev⟩)
  · intro v w ev ew hn he
    have h : a ⟨v,mx v ev⟩ = a ⟨w,mx w ew⟩ := by simpa [ax,mx v ev,mx w ew] using he
    exact hn (congrArg Subtype.val (haI h))
  · intro v w ev ew hn he
    have h : b ⟨v,my v ev⟩ = b ⟨w,my w ew⟩ := by simpa [bx,my v ev,my w ew] using he
    exact hn (congrArg Subtype.val (hbI h))
  · intro v ev ew
    simpa [ax,bx,mx v ev,my v ew] using (hlabels ⟨v,mx v ev⟩).2

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r55c_restore_twin_frequency
