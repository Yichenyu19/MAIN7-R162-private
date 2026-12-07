import Main7A2.AuditR59SaturatedTripleArms
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_six_three_remote_arms_impossible (hc : SevenCritical G)
    {x y w z t r : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hxt : x ≠ t) (hxr : x ≠ r)
    (hyz : y ≠ z) (hyt : y ≠ t) (hyr : y ≠ r)
    (hzt : z ≠ t) (hzr : z ≠ r) (htr : t ≠ r)
    (hz : G.degree z ≤ 5) (ht : G.degree t ≤ 5) (hr : G.degree r ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (d : (FanRoot G x y).Adj w t) (j : (FanRoot G x y).Adj w r)
    (hf : φ.colour f ∉ commonPresent φ) : False := by
  classical
  have outside {a b c : V} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
      (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (ha : G.degree a ≤ 5) (hb : G.degree b ≤ 5) (hc' : G.degree c ≤ 5)
      (A : (FanRoot G x y).Adj w a) (B : (FanRoot G x y).Adj w b)
      (D : (FanRoot G x y).Adj w c)
      (hA : φ.colour A ∉ commonPresent φ) : False := by
    by_cases hB : φ.colour B ∈ commonPresent φ
    · by_cases hD : φ.colour D ∈ commonPresent φ
      · exact five_six_three_legs_outside_common_impossible hc e hx hy hxw hxa hxb hxc
          hya hyb hyc hab hac hbc ha hb hc' φ f A B D hf hA hB hD
      · exact five_six_two_outside_arms_impossible hc e hx hy hxw hxw hxa hxc
          hya hyc hac ha hc' φ f A f D hf hA hf hD
    · exact five_six_two_outside_arms_impossible hc e hx hy hxw hxw hxa hxb
        hya hyb hab ha hb φ f A f B hf hA hf hB
  by_cases hg : φ.colour g ∈ commonPresent φ
  · by_cases hd : φ.colour d ∈ commonPresent φ
    · by_cases hj : φ.colour j ∈ commonPresent φ
      · have hsub : ({φ.colour g,φ.colour d,φ.colour j} : Finset (Fin 7)) ⊆ commonPresent φ := by
          intro c hc'
          simp only [mem_insert,mem_singleton] at hc'
          rcases hc' with h | h | h
          · exact h.symm ▸ hg
          · exact h.symm ▸ hd
          · exact h.symm ▸ hj
        have h := card_le_card hsub
        have hcard := commonPresent_card hc e φ
        rw [hx,hy] at hcard
        have h3 : ({φ.colour g,φ.colour d,φ.colour j} : Finset (Fin 7)).card = 3 := by
          simp [φ.proper g d hzt,φ.proper g j hzr,φ.proper d j htr]
        omega
      · exact outside hxr hxz hxt hyr hyz hyt hzr.symm htr.symm hzt hr hz ht j g d hj
    · exact outside hxt hxz hxr hyt hyz hyr hzt.symm htr hzr ht hz hr d g j hd
  · exact outside hxz hxt hxr hyz hyt hyr hzt hzr htr hz ht hr g d j hg

theorem five_six_retained_support_le_three (hc : SevenCritical G)
    {x y w : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (hf : φ.colour f ∉ commonPresent φ) :
    (lowHits G w).card ≤ 3 := by
  classical
  by_contra hn
  let L := (lowHits G w).erase y
  have hmem : y ∈ lowHits G w :=
    (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by omega⟩
  have hL : 3 ≤ L.card := by
    have h := card_erase_add_one hmem
    change L.card + 1 = (lowHits G w).card at h
    omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨t,ht,htn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z} : Finset V).card < L.card by simp; omega)
  have hzt : z ≠ t := fun h => htn (by simp [h])
  obtain ⟨r,hr,hrn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({z,t} : Finset V).card < L.card by rw [card_pair hzt]; omega)
  have hzr : z ≠ r := fun h => hrn (by simp [h])
  have htr : t ≠ r := fun h => hrn (by simp [h])
  obtain ⟨hzy,hzL⟩ := mem_erase.mp hz
  obtain ⟨hty,htL⟩ := mem_erase.mp ht
  obtain ⟨hry,hrL⟩ := mem_erase.mp hr
  obtain ⟨ewz,hzd⟩ := (mem_lowHits G w z).1 hzL
  obtain ⟨ewt,htd⟩ := (mem_lowHits G w t).1 htL
  obtain ⟨ewr,hrd⟩ := (mem_lowHits G w r).1 hrL
  have hxz : x ≠ z := by intro h; rw [h] at hx; omega
  have hxt : x ≠ t := by intro h; rw [h] at hx; omega
  have hxr : x ≠ r := by intro h; rw [h] at hx; omega
  exact five_six_three_remote_arms_impossible hc e hx hy hxw hxz hxt hxr
    hzy.symm hty.symm hry.symm hzt hzr htr hzd htd hrd φ f
    (fanRoot_adj_of_ne ewz hxw.symm f.ne.symm)
    (fanRoot_adj_of_ne ewt hxw.symm f.ne.symm)
    (fanRoot_adj_of_ne ewr hxw.symm f.ne.symm) hf

/-- At least two real full supports are nonsaturated if the
only nonfull neighbour of a five-vertex is a six-vertex. -/
theorem five_four_full_two_nonsaturated (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hF : (fullNeighbours G y).card = 4) :
    2 ≤ ((fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 3)).card := by
  classical
  let F := fullNeighbours G y
  have hxF : x ∉ F := by
    intro h
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hsub : insert x F ⊆ G.neighborFinset y := by
    intro w hw
    rcases mem_insert.mp hw with h | h
    · subst w; exact (G.mem_neighborFinset y x).2 e.symm
    · exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 h).1
  have he : insert x F = G.neighborFinset y := by
    apply eq_of_subset_of_card_le hsub
    rw [card_insert_of_notMem hxF,SimpleGraph.card_neighborFinset_eq_degree,hy]
    change F.card = 4 at hF
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hxcount := φ.degree_add_fanMissing e x
  simp only [hx,true_or,ite_true] at hxcount
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hab : b ≠ a := fun h => hbn (by simp [h])
  have hax := (mem_filter.mp ha).2
  have hbx := (mem_filter.mp hb).2
  have hay : ¬ φ.Missing y a := fun h => hc.no_seven_colour ⟨φ.restoreEdge a hax h⟩
  have hby : ¬ φ.Missing y b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b hbx h⟩
  obtain ⟨w,f,hfa⟩ := φ.exists_colour_of_not_missing hay
  obtain ⟨u,j,hjb⟩ := φ.exists_colour_of_not_missing hby
  have retained {v : V} (k : (FanRoot G x y).Adj y v)
      (hk : φ.Missing x (φ.colour k)) :
      v ∈ (fullNeighbours G y).filter (fun w => (lowHits G w).card ≤ 3) := by
    have hvx : v ≠ x := by
      intro h
      subst v
      exact (fanRoot_adj_iff.mp k).2 (Sym2.eq_swap (a := y) (b := x))
    have hv : v ∈ insert x F := by rw [he]; exact (G.mem_neighborFinset y v).2 (fanRoot_adj_iff.mp k).1
    have hvF := (mem_insert.mp hv).resolve_left hvx
    exact mem_filter.mpr ⟨hvF,five_six_retained_support_le_three hc e hx hy hvx.symm φ k
      (fun h => (mem_filter.mp h).2.1 hk)⟩
  have hwu : w ≠ u := by
    intro h; subst u; exact hab (hjb.symm.trans hfa)
  have hw := retained f (hfa.symm ▸ hax)
  have hu := retained j (hjb.symm ▸ hbx)
  have hsub' : ({w,u} : Finset V) ⊆ (fullNeighbours G y).filter
      (fun w => (lowHits G w).card ≤ 3) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    exact hv.elim (fun h => h.symm ▸ hw) (fun h => h.symm ▸ hu)
  have h := card_le_card hsub'
  rwa [card_pair hwu] at h

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_three_remote_arms_impossible
#print axioms Main7A2.AuditSpecial.five_six_retained_support_le_three
#print axioms Main7A2.AuditSpecial.five_four_full_two_nonsaturated
