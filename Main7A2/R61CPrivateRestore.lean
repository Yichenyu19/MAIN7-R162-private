import Main7A2.R61CPrivateOrientation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Actual restoration with four or more shared rows and one
private row on either side; no condition on equality of private
colours. The only remaining input is the physical frequency bound. -/
theorem r61c_restore_private_frequency {x y s p q : V} {Y : Finset V}
    (hs : s ∈ Y) (hp : p ∉ Y) (hq : q ∉ Y) (hpq : p ≠ q)
    (hind : ¬ G.Adj x y)
    (hx : G.neighborFinset x = insert p Y)
    (hy : G.neighborFinset y = insert q Y)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    (L : ↥Y → Finset (Fin 7)) (hrow : ∀ i, (L i).card = 2)
    (hmiss : ∀ (i : ↥Y) c, c ∈ L i → φ.Missing (i : V) c)
    (cp cq : Fin 7) (hpM : φ.Missing p cp) (hqM : φ.Missing q cq)
    (hfreq : ∀ c, (RowOrientation.occurs L c).card +
      (if c = cp then 1 else 0) + (if c = cq then 1 else 0) ≤ 2) :
    HasKColouring G 7 := by
  classical
  obtain ⟨a,b,ha,hb,hr,hprivate⟩ := RowOrientation.r61c_orient_two_private L hrow cp cq hfreq
  let ax (v : V) := if h : v ∈ Y then a ⟨v,h⟩ else cp
  let bx (v : V) := if h : v ∈ Y then b ⟨v,h⟩ else cq
  have mx (v : V) (e : G.Adj x v) : v = p ∨ v ∈ Y := by
    have h := (G.mem_neighborFinset x v).2 e
    rw [hx] at h
    exact mem_insert.mp h
  have my (v : V) (e : G.Adj y v) : v = q ∨ v ∈ Y := by
    have h := (G.mem_neighborFinset y v).2 e
    rw [hy] at h
    exact mem_insert.mp h
  have ex : G.Adj x s := (G.mem_neighborFinset x s).1 (by rw [hx]; exact mem_insert_of_mem hs)
  have ey : G.Adj y s := (G.mem_neighborFinset y s).1 (by rw [hy]; exact mem_insert_of_mem hs)
  have ma (i : ↥Y) : a i ∈ L i := by rw [(hr i).1]; simp
  have mb (i : ↥Y) : b i ∈ L i := by rw [(hr i).1]; simp
  apply r55c_restore_twin_rows ex ey hind φ ax bx
  · intro v ev
    by_cases h : v ∈ Y
    · simpa [ax,h] using hmiss ⟨v,h⟩ _ (ma ⟨v,h⟩)
    · have he := (mx v ev).resolve_right h
      subst v
      simpa [ax,hp] using hpM
  · intro v ev
    by_cases h : v ∈ Y
    · simpa [bx,h] using hmiss ⟨v,h⟩ _ (mb ⟨v,h⟩)
    · have he := (my v ev).resolve_right h
      subst v
      simpa [bx,hq] using hqM
  · intro v w ev ew hn he
    by_cases hv : v ∈ Y <;> by_cases hw : w ∈ Y
    · have hh : a ⟨v,hv⟩ = a ⟨w,hw⟩ := by simpa [ax,hv,hw] using he
      exact hn (congrArg Subtype.val (ha hh))
    · exact (hprivate ⟨v,hv⟩).1 (by simpa [ax,hv,hw] using he)
    · exact (hprivate ⟨w,hw⟩).1 (by simpa [ax,hv,hw] using he.symm)
    · exact hn (((mx v ev).resolve_right hv).trans ((mx w ew).resolve_right hw).symm)
  · intro v w ev ew hn he
    by_cases hv : v ∈ Y <;> by_cases hw : w ∈ Y
    · have hh : b ⟨v,hv⟩ = b ⟨w,hw⟩ := by simpa [bx,hv,hw] using he
      exact hn (congrArg Subtype.val (hb hh))
    · exact (hprivate ⟨v,hv⟩).2 (by simpa [bx,hv,hw] using he)
    · exact (hprivate ⟨w,hw⟩).2 (by simpa [bx,hv,hw] using he.symm)
    · exact hn (((my v ev).resolve_right hv).trans ((my w ew).resolve_right hw).symm)
  · intro v ev ew
    have h : v ∈ Y := by
      by_contra hn
      exact hpq (((mx v ev).resolve_right hn).symm.trans ((my v ew).resolve_right hn))
    simpa [ax,bx,h] using (hr ⟨v,h⟩).2

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r61c_restore_private_frequency
