import Main7A2.AuditR85R66SharedSixJointBound

open Finset Main7
noncomputable section
attribute [local instance] Classical.propDecidable

namespace Main7A2.Lean1R143
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the shared-six case, two independent five-owners cannot have
two common degree-seven supports. This is the exact R85 joint
restoration theorem, with the full-support hypotheses specialized. -/
theorem shared_six_common_full_card_le_one
    (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y s : V} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (hs : G.degree s = 6) (hxs : G.Adj x s) (hys : G.Adj y s) :
    ((fullNeighbours G x).filter (G.Adj y)).card ≤ 1 := by
  classical
  by_contra hlarge
  have hpos : 0 < ((fullNeighbours G x).filter (G.Adj y)).card := by omega
  obtain ⟨p,hpP⟩ := card_pos.mp hpos
  obtain ⟨q,hqP,hqp⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p} : Finset V).card <
      ((fullNeighbours G x).filter (G.Adj y)).card by
        simp
        omega)
  have hpF := (mem_filter.mp hpP).1
  have hpY := (mem_filter.mp hpP).2
  have hqF := (mem_filter.mp hqP).1
  have hqY := (mem_filter.mp hqP).2
  have hpX : G.Adj x p := (mem_fullNeighbours G x p).1 hpF |>.1
  have hqX : G.Adj x q := (mem_fullNeighbours G x q).1 hqF |>.1
  have hpdeg : G.degree p = 7 := ((mem_fullNeighbours G x p).1 hpF).2
  have hqdeg : G.degree q = 7 := ((mem_fullNeighbours G x q).1 hqF).2
  have hpS : p ≠ s := by
    intro h
    subst p
    rw [hs] at hpdeg
    omega
  have hqS : q ≠ s := by
    intro h
    subst q
    rw [hs] at hqdeg
    omega
  exact AuditSpecial.r85_shared_six_two_rows_impossible hc hS
    hxs.symm hys.symm hs hx hy hxy hind hpX hpS hqX hqS
    (fun h => hqp (by simp [h])) (Or.inl hpY) (Or.inl hqY)

end Main7A2.Lean1R143

#print axioms Main7A2.Lean1R143.shared_six_common_full_card_le_one
