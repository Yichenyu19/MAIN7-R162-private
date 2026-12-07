import Main7A2.R62CPhysicalPrivateCount
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The full physical row table with singletons at the two private
vertices can be restored whenever the frequency bound holds. -/
theorem r62c_restore_physical_private {x y s p q : V} {Y : Finset V}
    (hs : s ∈ Y) (hp : p ∉ Y) (hq : q ∉ Y) (hpq : p ≠ q)
    (hind : ¬ G.Adj x y)
    (hx : G.neighborFinset x = insert p Y) (hy : G.neighborFinset y = insert q Y)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    (L : ↥(insert p (insert q Y)) → Finset (Fin 7))
    (hrow : ∀ i, (L i).card = if (i : V) ∈ Y then 2 else 1)
    (hmiss : ∀ i c, c ∈ L i → φ.Missing (i : V) c)
    (hfreq : ∀ c, (RowOrientation.occurs L c).card ≤ 2) : HasKColouring G 7 := by
  classical
  let D := insert p (insert q Y)
  let ip : ↥D := ⟨p,by simp [D]⟩
  let iq : ↥D := ⟨q,by simp [D]⟩
  let inc (i : ↥Y) : ↥D := ⟨i,mem_insert_of_mem (mem_insert_of_mem i.property)⟩
  let K (i : ↥Y) := L (inc i)
  have hp1 : (L ip).card = 1 := by simpa [ip,hp] using hrow ip
  have hq1 : (L iq).card = 1 := by simpa [iq,hq] using hrow iq
  obtain ⟨cp,hcp⟩ := card_eq_one.mp hp1
  obtain ⟨cq,hcq⟩ := card_eq_one.mp hq1
  apply r61c_restore_private_frequency hs hp hq hpq hind hx hy φ K
    (fun i => by simpa [K,inc,i.property] using hrow (inc i))
    (fun i c hc => hmiss (inc i) c hc) cp cq
  · exact hmiss ip cp (by rw [hcp]; simp)
  · exact hmiss iq cq (by rw [hcq]; simp)
  · intro c
    have hh := r62c_physical_private_count hp hq hpq L c
    dsimp only at hh
    change (RowOrientation.occurs L c).card = (RowOrientation.occurs K c).card +
      (if c ∈ L ip then 1 else 0) + (if c ∈ L iq then 1 else 0) at hh
    rw [hcp,hcq] at hh
    have hf := hfreq c
    rw [hh] at hf
    simpa only [mem_singleton] using hf

/-- A triple frequency at a physical shared row is removable even
when the other occurrences are on private rows. -/
theorem r62c_private_triple_terminal {x y s p q : V} {Y : Finset V}
    (hs : s ∈ Y) (hp : p ∉ Y) (hq : q ∉ Y) (hpq : p ≠ q)
    (hind : ¬ G.Adj x y)
    (hx : G.neighborFinset x = insert p Y) (hy : G.neighborFinset y = insert q Y)
    (φ : ProperEdgeColouring (doubleStarCore G x y) 7)
    (L : ↥(insert p (insert q Y)) → Finset (Fin 7))
    (hrow : ∀ i, (L i).card = if (i : V) ∈ Y then 2 else 1)
    (hmiss : ∀ i c, c ∈ L i → φ.Missing (i : V) c)
    {β m : Fin 7} (hne : β ≠ m)
    (hβ : (RowOrientation.occurs L β).card ≤ 3)
    (hfreq : ∀ c, c ≠ β → (RowOrientation.occurs L c).card ≤ 2)
    (hm : ∀ i : ↥(insert p (insert q Y)), ¬ φ.Missing (i : V) m)
    (r : ↥(insert p (insert q Y))) (hr : β ∈ L r) : HasKColouring G 7 := by
  obtain ⟨ψ,K,hK,hKm,hKf⟩ := r62c_repair_physical_frequency φ L hmiss hne hβ hfreq hm r hr
  exact r62c_restore_physical_private hs hp hq hpq hind hx hy ψ K
    (fun i => (hK i).trans (hrow i)) hKm hKf

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r62c_restore_physical_private
#print axioms Main7A2.AuditSpecial.r62c_private_triple_terminal
