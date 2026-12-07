import Main7A2.R46CGenericCubicTwoBad
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditGeneralPalette
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

/-- The arbitrary-maximum-degree version of LMZ's cubic
support bound. It applies inside actual retained critical kernels. -/
theorem r46c_generic_cubic_two_good (hG : EdgeMinimalObstruction G k)
    (hcap : ∀ v, G.degree v ≤ k) (hk : 5 ≤ k)
    {y : V} (hy : G.degree y = 3) :
    2 ≤ ((G.neighborFinset y).filter (fun w =>
      G.degree w = k ∧ ∀ z, G.Adj w z → z ≠ y → k ≤ G.degree z + 1)).card := by
  classical
  let N := G.neighborFinset y
  let A := N.filter (fun w => G.degree w = k ∧
    ∀ z, G.Adj w z → z ≠ y → k ≤ G.degree z + 1)
  have hN : N.card = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree,hy]
  change 2 ≤ A.card
  by_cases hn : ∃ x ∈ N, G.degree x ≠ k
  · obtain ⟨x,hx,hnx⟩ := hn
    have e := (G.mem_neighborFinset y x).1 hx
    have hxsum := hG.adj_degree_sum_ge e
    have hxcap := hcap x
    have hxd : G.degree x = k-1 := by omega
    have hsub : N.erase x ⊆ A := by
      intro w hw
      obtain ⟨hwx,hwN⟩ := mem_erase.mp hw
      have ew := (G.mem_neighborFinset y w).1 hwN
      have hwk := AuditTight.tight_other_full hG hcap e (by omega) ew hwx
      refine mem_filter.mpr ⟨hwN,hwk,?_⟩
      intro z ez hzy
      by_cases hzx : z = x
      · rw [hzx,hxd]; omega
      obtain ⟨φ⟩ := hG.colour_delete_edge e.symm
      have h := tight_path_full_of_second_nonfull hG.uncolourable e.symm
        (by omega) (by omega) hwx.symm (fun h => hzx h.symm) hzy.symm ew ez.symm φ
      omega
    have h := card_le_card hsub
    rw [card_erase_of_mem hx,hN] at h
    omega
  have hall : ∀ x ∈ N, G.degree x = k := fun x hx => by
    by_contra h
    exact hn ⟨x,hx,h⟩
  by_contra ha
  let B := N \ A
  have hsub : A ⊆ N := filter_subset _ _
  have hB : B.card ≥ 2 := by
    dsimp [B]
    rw [card_sdiff_of_subset hsub,hN]
    omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨u,hu,hun⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w}:Finset V).card < B.card by simp; omega)
  have hwu : w ≠ u := fun h => hun (by simp [← h])
  obtain ⟨hwN,hwA⟩ := mem_sdiff.mp hw
  obtain ⟨huN,huA⟩ := mem_sdiff.mp hu
  obtain ⟨x,hx,hxn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w,u}:Finset V).card < N.card by rw [card_pair hwu,hN]; decide)
  have hxw : x ≠ w := fun h => hxn (by simp [h])
  have hxu : x ≠ u := fun h => hxn (by simp [h])
  have hxk := hall x hx
  have hwk := hall w hwN
  have huk := hall u huN
  have ex := (G.mem_neighborFinset y x).1 hx
  have ew := (G.mem_neighborFinset y w).1 hwN
  have eu := (G.mem_neighborFinset y u).1 huN
  have arm (v : V) (hvN : v ∈ N) (hvA : v ∉ A) :
      ∃ z, G.Adj v z ∧ z ≠ y ∧ G.degree z + 2 ≤ k := by
    by_contra hh
    apply hvA
    refine mem_filter.mpr ⟨hvN,hall v hvN,?_⟩
    intro z ez hzy
    by_contra h
    exact hh ⟨z,ez,hzy,by omega⟩
  obtain ⟨z,ez,hzy,hz⟩ := arm w hwN hwA
  obtain ⟨t,et,hty,ht⟩ := arm u huN huA
  have hxz : x ≠ z := by intro h; rw [← h,hxk] at hz; omega
  have hxt : x ≠ t := by intro h; rw [← h,hxk] at ht; omega
  obtain ⟨φ⟩ := hG.colour_delete_edge ex.symm
  obtain ⟨c,hc⟩ := near_common_unique hG.uncolourable ex.symm (by omega) φ
  have hcR : c ∈ commonPresent φ := by rw [hc]; simp
  have hcount := φ.degree_add_fanMissing ex.symm x
  simp only [hxk,true_or,ite_true] at hcount
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hax := (mem_filter.mp ha).2
  let f := (fanRoot_adj_of_ne ew.symm hxw.symm ew.ne.symm).symm
  let j := (fanRoot_adj_of_ne eu.symm hxu.symm eu.ne.symm).symm
  let g := fanRoot_adj_of_ne ez hxw.symm ew.ne.symm
  let d := fanRoot_adj_of_ne et hxu.symm eu.ne.symm
  -- The two distinct stem colours must occupy the two available slots.
  have hf' : φ.colour f = a ∨ φ.colour f = c := by
    rcases r46c_cubic_coverage hG.uncolourable ex.symm hxk hy φ hax hcR (φ.colour f) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact False.elim (h f rfl)
  have hj' : φ.colour j = a ∨ φ.colour j = c := by
    rcases r46c_cubic_coverage hG.uncolourable ex.symm hxk hy φ hax hcR (φ.colour j) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact False.elim (h j rfl)
  have hne := φ.proper f j hwu
  rcases hf' with hf | hf
  · have hj := hj'.resolve_left (fun h => hne (hf.trans h.symm))
    exact r46c_generic_cubic_two_bad hG.uncolourable hk ex.symm hxk hy hwk huk hxw hwu
      hxz hxt hzy.symm hty.symm hz ht φ hax hcR f g j d hf hj
  · have hj := hj'.resolve_right (fun h => hne (hf.trans h.symm))
    exact r46c_generic_cubic_two_bad hG.uncolourable hk ex.symm hxk hy huk hwk hxu hwu.symm
      hxt hxz hty.symm hzy.symm ht hz φ hax hcR j d f g hj hf

end Main7A2.AuditGeneralPalette
#print axioms Main7A2.AuditGeneralPalette.r46c_generic_cubic_two_good
