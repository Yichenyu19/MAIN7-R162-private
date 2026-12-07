import Main7A2.R46CFourThreeArms
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In an all-full quartic star at most two physical supports
have an additional quartic-or-lower neighbour. -/
theorem r46c_four_strong_bad_count (hc : SevenCritical G)
    {y : V} (hy : G.degree y = 4)
    (hall : (fullNeighbours G y).card = 4) :
    ((fullNeighbours G y).filter (fun w =>
      ∃ z, z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4)).card ≤ 2 := by
  classical
  let F := fullNeighbours G y
  let B := F.filter (fun w => ∃ z, z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4)
  have hF : F.card = 4 := hall
  have hsub : B ⊆ F := filter_subset _ _
  have hBmax := card_le_card hsub
  change B.card ≤ 2
  by_contra hn
  have hroot : ∃ x ∈ F, F.erase x ⊆ B := by
    by_cases h4 : B.card = 4
    · have h := eq_of_subset_of_card_le hsub (by omega : F.card ≤ B.card)
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < F.card by omega)
      exact ⟨x,hx,by rw [h]; exact erase_subset _ _⟩
    obtain ⟨x,hx,hxn⟩ := exists_mem_notMem_of_card_lt_card (show B.card < F.card by omega)
    have hbe : B = F.erase x := by
      apply eq_of_subset_of_card_le
      · intro w hw
        exact mem_erase.mpr ⟨fun h => hxn (h ▸ hw),hsub hw⟩
      · rw [card_erase_of_mem hx]
        omega
    exact ⟨x,hx,by rw [hbe]⟩
  obtain ⟨x,hx,hxb⟩ := hroot
  obtain ⟨eyx,hx7⟩ := (mem_fullNeighbours G y x).1 hx
  have hallN : F = G.neighborFinset y := by
    apply eq_of_subset_of_card_le
    · intro w hw
      exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 hw).1
    · rw [SimpleGraph.card_neighborFinset_eq_degree,hy,hF]
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour eyx.symm
  have hcount := φ.degree_add_fanMissing eyx.symm x
  simp only [hx7,true_or,ite_true] at hcount
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  have hax := (mem_filter.mp ha).2
  have hay : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hax h⟩
  have data {w : V} (f : (FanRoot G x y).Adj y w) :
      x ≠ w ∧ G.degree w = 7 ∧
        ∃ z, y ≠ z ∧ G.degree z ≤ 4 ∧ (FanRoot G x y).Adj w z := by
    have hxw : x ≠ w := by
      intro h
      subst w
      exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
    have ew := (fanRoot_adj_iff.mp f).1
    have hwF : w ∈ F := by rw [hallN]; exact (G.mem_neighborFinset y w).2 ew
    have hw7 := ((mem_fullNeighbours G y w).1 hwF).2
    obtain ⟨_,z,hzy,ewz,hz⟩ := mem_filter.mp (hxb (mem_erase.mpr ⟨hxw.symm,hwF⟩))
    exact ⟨hxw,hw7,z,hzy.symm,hz,fanRoot_adj_of_ne ewz hxw.symm f.ne.symm⟩
  obtain ⟨w,f,hf⟩ := φ.exists_colour_of_not_missing hay
  obtain ⟨hxw,hw7,z,hyz,hz,g⟩ := data f
  have hxz : x ≠ z := by intro h; rw [← h,hx7] at hz; omega
  let b := φ.colour g
  have hb : b ∈ commonPresent φ :=
    four_seven_strong_arm_common hc eyx.symm hx7 hy hxw hxz hyz hz φ f g
      (fun h => (mem_filter.mp h).2.1 (hf.symm ▸ hax))
  have hab : a ≠ b := fun h => (mem_filter.mp hb).2.1 (h ▸ hax)
  have hcard := commonPresent_card hc eyx.symm φ
  rw [hx7,hy] at hcard
  obtain ⟨c,hcR,hcn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < (commonPresent φ).card by simp; omega)
  have hbc : b ≠ c := fun h => hcn (by simp [h])
  have hac : a ≠ c := fun h => (mem_filter.mp hcR).2.1 (h ▸ hax)
  obtain ⟨u,j,hj⟩ := φ.exists_colour_of_not_missing (mem_filter.mp hb).2.2
  obtain ⟨v,l,hl⟩ := φ.exists_colour_of_not_missing (mem_filter.mp hcR).2.2
  obtain ⟨hxu,hu7,t,hyt,ht,d⟩ := data j
  obtain ⟨hxv,hv7,s,hys,hs,n⟩ := data l
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hab (hf.symm.trans hj)
  have hwv : w ≠ v := by
    intro h
    subst v
    exact hac (hf.symm.trans hl)
  have huv : u ≠ v := by
    intro h
    subst v
    exact hbc (hj.symm.trans hl)
  exact r46c_four_three_arms_impossible hc eyx.symm hx7 hy hw7 hu7 hv7
    hxw hxu hxv hwu hwv huv hyz hyt hys hz ht hs φ hax hb hcR hbc
    f g j d l n hf rfl hj hl

/-- Without fives, the all-full quartic pays at least one
whole charge unit, completing the H/P/F classification. -/
theorem r46c_no_five_all_full_two_private (hc : SevenCritical G)
    (hF : FiveVertices G = ∅) {y : V} (hy : G.degree y = 4)
    (hf : (fullNeighbours G y).card = 4) :
    2 ≤ (PrivateFourSlots G y).card := by
  classical
  let F := fullNeighbours G y
  let P := PrivateFourSlots G y
  let B := F.filter (fun w => ∃ z, z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4)
  have hB : B.card ≤ 2 := r46c_four_strong_bad_count hc hy hf
  have hcover : F ⊆ P ∪ B := by
    intro w hw
    have eyw := ((mem_fullNeighbours G y w).1 hw).1
    by_cases hL : lowHits G w = {y}
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,by rw [hL,card_singleton]⟩)
    obtain ⟨z,hzy,ewz,hz⟩ := quartic_nonprivate_has_remote hy eyw hL
    have hn5 : G.degree z ≠ 5 := by
      intro h
      have hm : z ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,h⟩
      rw [hF] at hm
      simp at hm
    exact mem_union_right _ (mem_filter.mpr ⟨hw,z,hzy,ewz,by omega⟩)
  have h := card_le_card hcover
  have hh := card_union_le P B
  change F.card = 4 at hf
  change 2 ≤ P.card
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r46c_four_strong_bad_count
#print axioms Main7A2.AuditSpecial.r46c_no_five_all_full_two_private
