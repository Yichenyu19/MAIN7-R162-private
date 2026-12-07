import Main7A2.AuditSpecialTightSix

open Finset Main7 Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem count_neighbours (A : Finset V) (v : V) :
    neighboursIn G A v = ((A.filter (G.Adj v)).card : ℤ) := by
  unfold neighboursIn
  rw [← Finset.sum_filter]
  simp

/-- The physical pure-degree form of the B-centre donor lemma.
No external tight-path contract is required. -/
theorem cubic_six_three_clean (hc : SevenCritical G) {x y : V}
    (hxy : G.Adj x y) (hx : G.degree x = 3) (hy : G.degree y = 6) :
    3 ≤ neighboursIn G (cleanFull G) y := by
  classical
  let N := (G.neighborFinset y).erase x
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy]
  have Ndata (w : V) (hw : w ∈ N) : w ≠ x ∧ G.Adj y w := by
    obtain ⟨hn,ha⟩ := mem_erase.mp hw
    exact ⟨hn,(G.mem_neighborFinset y w).1 ha⟩
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hF : 5 ≤ F.card := by
    have hh := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at hh
    omega
  have hfsub : F ⊆ N := by
    intro w hw
    obtain ⟨ha,_,hn⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hn,ha⟩
  have heq : F = N := Finset.eq_of_subset_of_card_le hfsub (by omega)
  let S := N.filter (G.Adj x)
  let D := N.filter (fun w => ¬ G.Adj x w)
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwn,ha⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨(Ndata w hwn).2.ne.symm,(G.mem_neighborFinset x w).2 ha⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),
      SimpleGraph.card_neighborFinset_eq_degree,hx] at h
    omega
  have hpart := card_filter_add_card_filter_not (s := N) (G.Adj x)
  change S.card + D.card = N.card at hpart
  have hD : 3 ≤ D.card := by omega
  have hclean : D ⊆ (cleanFull G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨hwn,hnx⟩ := mem_filter.mp hw
    have hwF : w ∈ F := heq.symm ▸ hwn
    have hw7 := (mem_filter.mp hwF).2.1
    have hw7' : w ∈ degreeClass G 7 := (mem_degreeClass G w 7).2 hw7
    have hnc : w ∉ cubicSupports G := by
      intro hs
      have hp := (mem_filter.mp hs).2
      rw [count_neighbours] at hp
      obtain ⟨z,hz⟩ := Finset.card_pos.mp
        (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
      obtain ⟨hzC,hwz⟩ := mem_filter.mp hz
      have hz3 := (mem_degreeClass G z 3).1 hzC
      have hxz : x ≠ z := by intro h; subst z; exact hnx hwz.symm
      have hyz : y ≠ z := by intro h; subst z; omega
      exact cubic_six_no_remote_low hc hxy hx hy (by omega)
        (Ndata w hwn).1.symm hxz hyz (Ndata w hwn).2 hwz.symm
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw7',hnc⟩,(Ndata w hwn).2⟩
  have hcard := card_le_card hclean
  rw [count_neighbours]
  omega

/-- The two actual special-centre exclusions supply the upstream
structure for the previously verified pure-cubic terminal. -/
theorem pure_cubic_of_no_special (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hS : defectSum G ≤ 2)
    (noB : ∀ x y : V, G.degree x = 3 → G.degree y = 6 → ¬ G.Adj x y)
    (noC : ∀ x z y : V, G.degree x = 3 → G.degree z = 3 → G.degree y = 7 →
      x ≠ z → G.Adj x y → G.Adj z y → False) : False := by
  classical
  have hfull (x y : V) (hx : G.degree x = 3) (e : G.Adj x y) : G.degree y = 7 := by
    have hh := hc.vizing_adjacency e
    have hsub : ((G.neighborFinset x).filter (fun v => G.degree v = 7 ∧ v ≠ y)) ⊆
        G.neighborFinset x := filter_subset _ _
    have hcard := card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx] at hcard
    rcases hd y with h3 | h6 | h7
    · omega
    · exact (noB x y hx h6 e).elim
    · exact h7
  have hprivate (y : V) (hy : G.degree y = 7) :
      neighboursIn G (degreeClass G 3) y ≤ 1 := by
    rw [count_neighbours]
    have hcard : ((degreeClass G 3).filter (G.Adj y)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx z hz
      obtain ⟨hxC,hyx⟩ := mem_filter.mp hx
      obtain ⟨hzC,hyz⟩ := mem_filter.mp hz
      by_contra hn
      exact noC x z y ((mem_degreeClass G x 3).1 hxC)
        ((mem_degreeClass G z 3).1 hzC) hy hn hyx.symm hyz.symm
    omega
  exact AuditReceiver.pure_cubic_domain_impossible hc hd hS hfull hprivate

/-- The exact final edge inequality in the pure-degree region once
the two physical special-centre types have been excluded. -/
theorem pure_cubic_edge_bound_of_no_special (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (noB : ∀ x y : V, G.degree x = 3 → G.degree y = 6 → ¬ G.Adj x y)
    (noC : ∀ x z y : V, G.degree x = 3 → G.degree z = 3 → G.degree y = 7 →
      x ≠ z → G.Adj x y → G.Adj z y → False) :
    3 * vertexCount (V := V) + 2 ≤ edgeCount G := by
  apply edge_bound_of_defect_ge_four G
  by_contra hn
  obtain ⟨k,hk⟩ := defectSum_even G
  exact pure_cubic_of_no_special hc hd (by omega) noB noC

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.cubic_six_three_clean
#print axioms Main7A2.AuditSpecial.pure_cubic_of_no_special
#print axioms Main7A2.AuditSpecial.pure_cubic_edge_bound_of_no_special
