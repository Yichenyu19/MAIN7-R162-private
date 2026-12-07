import Main7A2.AuditReceiverCapacity
import Main7A2.AuditPureCubicCounting

open Finset Main7 Main7.ProperEdgeColouring Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditReceiver

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem count_neighbours (A : Finset V) (v : V) :
    neighboursIn G A v = ((A.filter (G.Adj v)).card : ℤ) := by
  unfold neighboursIn
  rw [← Finset.sum_filter]
  simp

private theorem card_le_two_of_no_triple (S : Finset V)
    (h : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w → False) :
    S.card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have he := Finset.card_erase_of_mem hu
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (S.erase u).card by omega)
  have hf := Finset.card_erase_of_mem hv
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < ((S.erase u).erase v).card by omega)
  obtain ⟨hvu,hvS⟩ := mem_erase.mp hv
  obtain ⟨hwv,hw'⟩ := mem_erase.mp hw
  obtain ⟨hwu,hwS⟩ := mem_erase.mp hw'
  exact h u hu v hvS w hwS hvu.symm hwu.symm hwv.symm

/-- Two clean receivers, on the actual physical neighbourhood, for the
pure cubic domain. No abstract receiver assumption remains. -/
theorem pure_cubic_two_receivers (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (private_support : ∀ v : V, G.degree v = 7 →
      neighboursIn G (degreeClass G 3) v ≤ 1)
    {y : V} (hy : y ∈ cubicSupports G) :
    2 ≤ neighboursIn G (cleanFull G) y := by
  classical
  obtain ⟨hyQ,hypos⟩ := mem_filter.mp hy
  have hy7 := (mem_degreeClass G y 7).1 hyQ
  rw [count_neighbours] at hypos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
  obtain ⟨hxC,hyx⟩ := mem_filter.mp hx
  have hx3 := (mem_degreeClass G x 3).1 hxC
  have hxy := hyx.symm
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour hxy
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc hxy hx3 hy7 φ
  let N := (G.neighborFinset y).erase x
  have hxN := (G.mem_neighborFinset y x).2 hyx
  have hN : N.card = 6 := by
    dsimp [N]
    rw [card_erase_of_mem hxN,SimpleGraph.card_neighborFinset_eq_degree,hy7]
  have Ndata (w : V) (hw : w ∈ N) : w ≠ x ∧ G.Adj y w := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hw
    exact ⟨hne,(G.mem_neighborFinset y w).1 hm⟩
  have stem (w : V) (hw : w ∈ N) : (FanRoot G x y).Adj y w := by
    obtain ⟨hn,he⟩ := Ndata w hw
    exact (fanRoot_adj_of_ne he.symm hn he.ne.symm).symm
  have no_cubic (w : V) (hw : w ∈ N) : G.degree w ≠ 3 := by
    intro hw3
    have h := private_support y hy7
    rw [count_neighbours] at h
    have h1 : ((degreeClass G 3).filter (G.Adj y)).card ≤ 1 := by omega
    have hw' : w ∈ (degreeClass G 3).filter (G.Adj y) :=
      mem_filter.mpr ⟨(mem_degreeClass G w 3).2 hw3,(Ndata w hw).2⟩
    exact (Ndata w hw).1 (Finset.card_le_one.mp h1 w hw' x hx)
  let F := N.filter (fun w => G.degree w = 7)
  let W := N.filter (fun w => G.degree w = 6)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hyx
    have he : (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x) = F := by
      ext w
      simp only [F,N,mem_filter,mem_erase]
      tauto
    rw [he,hx3] at h
    omega
  have hFW : Disjoint F W := by
    apply Finset.disjoint_left.mpr
    intro w hf hw
    have h7 := (mem_filter.mp hf).2
    have h6 := (mem_filter.mp hw).2
    omega
  have hW : W.card ≤ 1 := by
    have hsub : F ∪ W ⊆ N := Finset.union_subset (filter_subset _ _) (filter_subset _ _)
    have h := card_le_card hsub
    rw [card_union_of_disjoint hFW,hN] at h
    omega
  have six_unique (u v : V) (hu : u ∈ N) (hv : v ∈ N)
      (hu6 : G.degree u = 6) (hv6 : G.degree v = 6) : u = v :=
    Finset.card_le_one.mp hW u (mem_filter.mpr ⟨hu,hu6⟩) v (mem_filter.mpr ⟨hv,hv6⟩)
  let S := N.filter (G.Adj x)
  have hS : S.card ≤ 2 := by
    have hsub : S ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      obtain ⟨hwn,ha⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨(Ndata w hwn).2.ne.symm,(G.mem_neighborFinset x w).2 ha⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem ((G.mem_neighborFinset x y).2 hxy),
      SimpleGraph.card_neighborFinset_eq_degree,hx3] at h
    omega
  let T := N.filter (fun w => ¬ G.Adj x w ∧ w ∉ cleanFull G)
  have tclass (w : V) (hw : w ∈ T) :
      G.degree w = 6 ∨ ∃ a : Arm G x y, a.w = w := by
    obtain ⟨hwn,hnx,hnclean⟩ := mem_filter.mp hw
    rcases hd w with h3 | h6 | h7
    · exact False.elim (no_cubic w hwn h3)
    · exact .inl h6
    · have hsup : w ∈ cubicSupports G := by
        by_contra hn
        exact hnclean (mem_sdiff.mpr ⟨(mem_degreeClass G w 7).2 h7,hn⟩)
      have hp := (mem_filter.mp hsup).2
      rw [count_neighbours] at hp
      obtain ⟨z,hz⟩ := Finset.card_pos.mp
        (show 0 < ((degreeClass G 3).filter (G.Adj w)).card by omega)
      obtain ⟨hzC,hwz⟩ := mem_filter.mp hz
      have hz3 := (mem_degreeClass G z 3).1 hzC
      have hzx : z ≠ x := by intro h; subst z; exact hnx hwz.symm
      have hzy : z ≠ y := by intro h; subst z; omega
      let a : Arm G x y := ⟨w,z,(Ndata w hwn).1.symm,hzx.symm,hzy.symm,hz3,
        stem w hwn,fanRoot_adj_of_ne hwz.symm hzx hzy⟩
      exact .inr ⟨a,rfl⟩
  have hT : T.card ≤ 2 := by
    apply card_le_two_of_no_triple
    intro u hu v hv w hw huv huw hvw
    have huN := (mem_filter.mp hu).1
    have hvN := (mem_filter.mp hv).1
    have hwN := (mem_filter.mp hw).1
    rcases tclass u hu with hu6 | ⟨a,ha⟩
    · rcases tclass v hv with hv6 | ⟨b,hb⟩
      · exact huv (six_unique u v huN hvN hu6 hv6)
      · rcases tclass w hw with hw6 | ⟨d,hd'⟩
        · exact huw (six_unique u w huN hwN hu6 hw6)
        · subst v; subst w
          exact no_two_remote_with_six hc hxy hx3 hy7 φ γ hpx hpy b d hvw
            hu6 (stem u huN) huv.symm huw.symm
    · rcases tclass v hv with hv6 | ⟨b,hb⟩
      · rcases tclass w hw with hw6 | ⟨d,hd'⟩
        · exact hvw (six_unique v w hvN hwN hv6 hw6)
        · subst u; subst w
          exact no_two_remote_with_six hc hxy hx3 hy7 φ γ hpx hpy a d huw
            hv6 (stem v hvN) huv hvw.symm
      · rcases tclass w hw with hw6 | ⟨d,hd'⟩
        · subst u; subst v
          exact no_two_remote_with_six hc hxy hx3 hy7 φ γ hpx hpy a b huv
            hw6 (stem w hwN) huw hvw
        · subst u; subst v; subst w
          exact no_three_remote_arms hc hxy hx3 hy7 φ γ hpx hpy a b d huv huw hvw
  let C := (cleanFull G).filter (G.Adj y)
  have hcover : N ⊆ (S ∪ T) ∪ C := by
    intro w hw
    by_cases h : G.Adj x w
    · exact mem_union_left C (mem_union_left T (mem_filter.mpr ⟨hw,h⟩))
    · by_cases h' : w ∈ cleanFull G
      · exact mem_union_right (S ∪ T) (mem_filter.mpr ⟨h',(Ndata w hw).2⟩)
      · exact mem_union_left C (mem_union_right S (mem_filter.mpr ⟨hw,h,h'⟩))
  have hcard := card_le_card hcover
  have h1 := card_union_le S T
  have h2 := card_union_le (S ∪ T) C
  rw [count_neighbours]
  change 2 ≤ (C.card : ℤ)
  omega

/-- Complete pure-cubic branch at the explicit upstream structure
contract. The receiver theorem is no longer a hypothesis. -/
theorem pure_cubic_domain_impossible (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hS : defectSum G ≤ 2)
    (cubic_full : ∀ x y : V, G.degree x = 3 → G.Adj x y → G.degree y = 7)
    (private_support : ∀ y : V, G.degree y = 7 →
      neighboursIn G (degreeClass G 3) y ≤ 1) : False := by
  exact pure_cubic_counting_impossible G hc hd hS cubic_full private_support
    (fun y hy => pure_cubic_two_receivers hc hd private_support hy)

end Main7A2.AuditReceiver

#print axioms Main7A2.AuditReceiver.pure_cubic_two_receivers
#print axioms Main7A2.AuditReceiver.pure_cubic_domain_impossible
