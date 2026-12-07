import Main7A2.R62CIndependentDichotomyClosed
import Main7A2.AuditR85R66SharedSixFirstBound
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
/-- Three five-legs at a six force nine full vertices without any
minimum-degree or global independence assumption. -/
theorem r63c_triple_six_nine_full_general (hc : SevenCritical G)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    9 ≤ (degreeClass G 7).card := by
  classical
  have other (v : V) (hv : G.degree v = 5) (ev : G.Adj s v)
      (h3 : (fullNeighbours G v).card = 3) :
      ∃ p, G.Adj v p ∧ p ≠ s ∧ G.degree p < 7 := by
    let F := fullNeighbours G v
    have hsF : s ∉ F := by
      intro h
      have hh := (mem_fullNeighbours G v s).1 h |>.2
      omega
    have hsmall : (insert s F).card < (G.neighborFinset v).card := by
      rw [card_insert_of_notMem hsF,SimpleGraph.card_neighborFinset_eq_degree,hv]
      change F.card = 3 at h3
      omega
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have ep := (G.mem_neighborFinset v p).1 hp
    have hpF : p ∉ F := fun h => hn (mem_insert_of_mem h)
    have hp7 : G.degree p ≠ 7 := fun h => hpF ((mem_fullNeighbours G v p).2 ⟨ep,h⟩)
    exact ⟨p,ep,fun h => hn (by simp [h]),by have h := hc.max_degree_le p; omega⟩
  have pair {a b c : V} (ha : G.degree a = 5) (hb : G.degree b = 5) (hc' : G.degree c = 5)
      (ea : G.Adj s a) (eb : G.Adj s b) (ec : G.Adj s c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      (fullNeighbours G a ∩ fullNeighbours G b).card ≤ 1 ∧
      ((fullNeighbours G a).card = 3 ∨ (fullNeighbours G b).card = 3 →
        (fullNeighbours G a ∩ fullNeighbours G b).card = 0) := by
    refine ⟨r58c_triple_six_common_full_cap hc hs ha hb hc' ea eb ec hab hac hbc,?_⟩
    intro hh
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    rcases hh with hh | hh
    · obtain ⟨p,ep,hps,hp⟩ := other a ha ea hh
      exact disjoint_left.mp ((r58c_triple_six_owner_capacity hc hs ha hb hc' ea eb ec hab hac hbc).2 p ep hps hp)
        (mem_inter.mp hw).1 (mem_inter.mp hw).2
    · obtain ⟨p,ep,hps,hp⟩ := other b hb eb hh
      exact disjoint_left.mp ((r58c_triple_six_owner_capacity hc hs hb ha hc' eb ea ec hab.symm hbc hac).2 p ep hps hp)
        (mem_inter.mp hw).2 (mem_inter.mp hw).1
  have hA := (r58c_triple_six_owner_capacity hc hs hx hy hz ex ey ez hxy hxz hyz).1
  have hB := (r58c_triple_six_owner_capacity hc hs hy hx hz ey ex ez hxy.symm hyz hxz).1
  have hC := (r58c_triple_six_owner_capacity hc hs hz hx hy ez ex ey hxz.symm hyz.symm hxy).1
  obtain ⟨hAB,hAB0⟩ := pair hx hy hz ex ey ez hxy hxz hyz
  obtain ⟨hAC,hAC0⟩ := pair hx hz hy ex ez ey hxz hxy hyz.symm
  obtain ⟨hBC,hBC0⟩ := pair hy hz hx ey ez ex hyz hxy.symm hxz.symm
  have hU := r58c_three_set_union hA hB hC hAB hAC hBC hAB0 hAC0 hBC0
  apply le_trans hU
  apply card_le_card
  intro w hw
  have hm : w ∈ fullNeighbours G x ∨ w ∈ fullNeighbours G y ∨ w ∈ fullNeighbours G z := by
    simpa only [mem_union,or_assoc] using hw
  rcases hm with hm | hm | hm
  · exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G x w).1 hm).2
  · exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G y w).1 hm).2
  · exact (mem_degreeClass G w 7).2 ((mem_fullNeighbours G z w).1 hm).2

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r63c_triple_six_nine_full_general
