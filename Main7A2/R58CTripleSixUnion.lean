import Main7A2.R58CTripleSixRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Three sets with sizes at least three, pair intersections at most
one, and no intersection touching a three-set, occupy at least nine
physical elements. -/
theorem r58c_three_set_union {A B C : Finset V}
    (ha : 3 ≤ A.card) (hb : 3 ≤ B.card) (hc : 3 ≤ C.card)
    (hab : (A ∩ B).card ≤ 1) (hac : (A ∩ C).card ≤ 1) (hbc : (B ∩ C).card ≤ 1)
    (hab0 : A.card = 3 ∨ B.card = 3 → (A ∩ B).card = 0)
    (hac0 : A.card = 3 ∨ C.card = 3 → (A ∩ C).card = 0)
    (hbc0 : B.card = 3 ∨ C.card = 3 → (B ∩ C).card = 0) :
    9 ≤ (A ∪ B ∪ C).card := by
  classical
  have h1 := card_union_add_card_inter A B
  have h2 := card_union_add_card_inter (A ∪ B) C
  have he : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext v
    simp only [mem_inter,mem_union]
    tauto
  have h3 := card_union_le (A ∩ C) (B ∩ C)
  rw [← he] at h3
  by_cases ha3 : A.card = 3 <;> by_cases hb3 : B.card = 3 <;>
    by_cases hc3 : C.card = 3
  all_goals
    have hAB : (A ∩ B).card = 0 ∨ 4 ≤ A.card ∧ 4 ≤ B.card := by
      by_cases h : A.card = 3 ∨ B.card = 3
      · exact .inl (hab0 h)
      · push_neg at h
        exact .inr ⟨by omega,by omega⟩
    have hAC : (A ∩ C).card = 0 ∨ 4 ≤ A.card ∧ 4 ≤ C.card := by
      by_cases h : A.card = 3 ∨ C.card = 3
      · exact .inl (hac0 h)
      · push_neg at h
        exact .inr ⟨by omega,by omega⟩
    have hBC : (B ∩ C).card = 0 ∨ 4 ≤ B.card ∧ 4 ≤ C.card := by
      by_cases h : B.card = 3 ∨ C.card = 3
      · exact .inl (hbc0 h)
      · push_neg at h
        exact .inr ⟨by omega,by omega⟩
    omega

/-- With independent five owners and minimum degree five, three
five-legs at a six force at least nine distinct full vertices. -/
theorem r58c_triple_six_nine_full (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    {s x y z : V} (hs : G.degree s = 6)
    (hx : G.degree x = 5) (hy : G.degree y = 5) (hz : G.degree z = 5)
    (ex : G.Adj s x) (ey : G.Adj s y) (ez : G.Adj s z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    9 ≤ (degreeClass G 7).card := by
  classical
  have other (v : V) (hv : G.degree v = 5) (ev : G.Adj s v)
      (h3 : (fullNeighbours G v).card = 3) :
      ∃ p, G.Adj v p ∧ p ≠ s ∧ G.degree p < 7 := by
    let S := (G.neighborFinset v).filter (fun w => G.degree w = 6)
    have hpart := r68_five_six_full_partition hc hv
      (fun w _ h => by have := hmin w; omega)
      (fun w e h => hind v w hv h e)
    have hsS : s ∈ S := mem_filter.mpr ⟨(G.mem_neighborFinset v s).2 ev.symm,hs⟩
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({s}:Finset V).card < S.card by simp; change 1 < S.card; change (fullNeighbours G v).card + S.card = 5 at hpart; omega)
    exact ⟨p,(G.mem_neighborFinset v p).1 (mem_filter.mp hp).1,
      fun h => hn (by simp [h]),by have h := (mem_filter.mp hp).2; omega⟩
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
#print axioms Main7A2.AuditSpecial.r58c_three_set_union
#print axioms Main7A2.AuditSpecial.r58c_triple_six_nine_full
