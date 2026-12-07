import Main7A2.R85CCubicSaturation
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cubic_five_meets_all_free (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    ∀ q∈FreeFull G, G.Adj b q := by
  classical
  obtain ⟨_,_,hF,_⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  obtain ⟨_,hb2,_⟩ := two_two_cubic_clean_saturation hc h2 hQ hv hb e
  let T := (G.neighborFinset b).filter (fun w => G.degree w=6 ∧ w≠v)
  let C := (CleanSix G).filter (G.Adj b)
  let F := (FreeFull G).filter (G.Adj b)
  have ht : 4≤T.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
    change 7≤G.degree v+T.card at h
    omega
  have hs : T ⊆ C ∪ F := by
    intro w hw
    obtain ⟨hwN,hw6,_⟩ := mem_filter.mp hw
    have ebw := (G.mem_neighborFinset b w).1 hwN
    have hm := (mem_degreeClass G w 6).2 hw6
    rw [full_split hc] at hm
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact False.elim (five_avoids_two_support hc hb hm ebw)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,ebw⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,ebw⟩)
  have hh := card_le_card hs
  have hu := card_union_le C F
  have hC : C.card=2 := by
    rw [r35c_neighboursIn_card] at hb2
    exact_mod_cast hb2
  have hEq : F=FreeFull G := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  intro q hq
  exact (mem_filter.mp (hEq.symm ▸ hq)).2

theorem cubic_free_pair_complete (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v)
    {q r : V} (hq : q∈FreeFull G) (hr : r∈FreeFull G) (hne : q≠r) :
    G.Adj q r := by
  classical
  obtain ⟨_,_,hF,hrow⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  obtain ⟨hcrow,_,_⟩ := two_two_cubic_clean_saturation hc h2 hQ hv hb e
  have hq' := mem_filter.mp (hrow.symm ▸ hq)
  have eqv := ((G.mem_neighborFinset v q).1 hq'.1).symm
  let T := (G.neighborFinset q).filter (fun w => G.degree w=6 ∧ w≠v)
  let C := (CleanSix G).filter (G.Adj q)
  let F := ((FreeFull G).erase q).filter (G.Adj q)
  have ht : 4≤T.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six eqv
    change 7≤G.degree v+T.card at h
    omega
  have hs : T ⊆ C ∪ F := by
    intro w hw
    obtain ⟨hwN,hw6,_⟩ := mem_filter.mp hw
    have e' := (G.mem_neighborFinset q w).1 hwN
    have hm := (mem_degreeClass G w 6).2 hw6
    rw [full_split hc] at hm
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact False.elim (two_support_avoids_cubic_full hc hv hm eqv hq'.2 e'.symm)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,e'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨e'.ne.symm,hm⟩,e'⟩)
  have hh := card_le_card hs
  have hu := card_union_le C F
  have hC : C.card=3 := by
    have h := hcrow q hq
    rw [r35c_neighboursIn_card] at h
    exact_mod_cast h
  have hf : ((FreeFull G).erase q).card=1 := by rw [card_erase_of_mem hq,hF]
  have he : F=(FreeFull G).erase q := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hm : r∈F := he.symm ▸ mem_erase.mpr ⟨hne.symm,hr⟩
  exact (mem_filter.mp hm).2

theorem cubic_free_neighbour_subset (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v)
    {q : V} (hq : q∈FreeFull G) :
    G.neighborFinset q ⊆ insert v (insert b (CleanSix G ∪ FreeFull G)) := by
  classical
  obtain ⟨_,_,hF,hrow⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  obtain ⟨hcrow,_,_⟩ := two_two_cubic_clean_saturation hc h2 hQ hv hb e
  let C := (CleanSix G).filter (G.Adj q)
  let F := (FreeFull G).erase q
  let U := insert v (insert b (C ∪ F))
  have hC : C.card=3 := by
    have h := hcrow q hq
    rw [r35c_neighboursIn_card] at h
    exact_mod_cast h
  have hf : F.card=1 := by rw [card_erase_of_mem hq,hF]
  have hd : Disjoint C F := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact (mem_sdiff.mp (mem_erase.mp hw').2).2 (mem_union_right _ (mem_filter.mp hw).1)
  have hfull (w : V) (hw : w∈C∪F) : G.degree w=6 := by
    rcases mem_union.mp hw with hw | hw
    · exact (mem_degreeClass G w 6).1 (mem_filter.mp (mem_filter.mp hw).1).1
    · exact (mem_degreeClass G w 6).1 (mem_sdiff.mp (mem_erase.mp hw).2).1
  have hbn : b∉C∪F := by intro h; have := hfull b h; omega
  have hvn : v∉insert b (C∪F) := by
    intro h
    rcases mem_insert.mp h with h | h
    · rw [h,hb] at hv
      omega
    · have := hfull v h
      omega
  have hU : U.card=6 := by
    unfold U
    rw [card_insert_of_notMem hvn,card_insert_of_notMem hbn,card_union_of_disjoint hd,hC,hf]
  have hs : U⊆G.neighborFinset q := by
    intro w hw
    rcases mem_insert.mp hw with h | hw
    · subst w
      exact (G.mem_neighborFinset q v).2 ((G.mem_neighborFinset v q).1 (mem_filter.mp (hrow.symm ▸ hq)).1).symm
    · rcases mem_insert.mp hw with h | hw
      · subst w
        exact (G.mem_neighborFinset q b).2 (cubic_five_meets_all_free hc h2 hQ hv hb e q hq).symm
      · rcases mem_union.mp hw with hw | hw
        · exact (G.mem_neighborFinset q w).2 (mem_filter.mp hw).2
        · exact (G.mem_neighborFinset q w).2 (cubic_free_pair_complete hc h2 hQ hv hb e hq (mem_erase.mp hw).2 (mem_erase.mp hw).1.symm)
  have he : U=G.neighborFinset q := eq_of_subset_of_card_le hs (by
    rw [hU,SimpleGraph.card_neighborFinset_eq_degree]
    exact le_of_eq ((mem_degreeClass G q 6).1 (mem_sdiff.mp hq).1))
  rw [← he]
  exact insert_subset_insert v (insert_subset_insert b (union_subset_union (filter_subset _ _) (erase_subset _ _)))

theorem two_two_cubic_five_unique (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    degreeClass G 5={b} := by
  classical
  apply Subset.antisymm
  · intro w hw
    have hw5 := (mem_degreeClass G w 5).1 hw
    apply mem_singleton.mpr
    by_contra hn
    obtain ⟨q,hq⟩ := card_pos.mp (show 0<(FullRow G w).card by
      have h := full_neighbours_two hc w
      change 2≤(FullRow G w).card at h
      omega)
    have ewq := (G.mem_neighborFinset w q).1 (mem_filter.mp hq).1
    have hq6 := (mem_filter.mp hq).2
    have hq' := (mem_degreeClass G q 6).2 hq6
    rw [full_split hc] at hq'
    rcases mem_union.mp hq' with hq' | hq'
    · rcases mem_union.mp hq' with hs | hs
      · exact five_avoids_two_support hc hw5 hs ewq
      · have h := (two_two_cubic_clean_saturation hc h2 hQ hv hb e).2.2 q hs ((G.mem_neighborFinset q w).2 ewq.symm)
        rcases mem_union.mp h with h | h
        · obtain ⟨a,ha,ea⟩ := two_support_mem.mp h
          have hh := two_owner_full hc ha ea
          omega
        · rcases mem_insert.mp h with h | h
          · exact hn h
          · have hh := (mem_degreeClass G w 6).1 (mem_sdiff.mp h).1
            omega
    · have h := cubic_free_neighbour_subset hc h2 hQ hv hb e hq' ((G.mem_neighborFinset q w).2 ewq.symm)
      rcases mem_insert.mp h with h | h
      · rw [h,hv] at hw5
        omega
      · rcases mem_insert.mp h with h | h
        · exact hn h
        · rcases mem_union.mp h with h | h
          · have hh := (mem_degreeClass G w 6).1 (mem_filter.mp h).1
            omega
          · have hh := (mem_degreeClass G w 6).1 (mem_sdiff.mp h).1
            omega
  · exact singleton_subset_iff.mpr ((mem_degreeClass G b 5).2 hb)

theorem two_two_cubic_order_fourteen (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    (hbad : 2*edgeCount G-5*vertexCount (V := V)≤2) :
    (degreeClass G 5).card=1 ∧ Fintype.card V=14 := by
  obtain ⟨h3,h4,h6⟩ := two_two_bad_unique_cubic hc h2 hQ hbad
  obtain ⟨v,hv⟩ := card_pos.mp (show 0<(degreeClass G 3).card by omega)
  have hv3 := (mem_degreeClass G v 3).1 hv
  obtain ⟨b,e,hb⟩ := cubic_five_neighbour hc h2 hQ hv3
  have he := two_two_cubic_five_unique hc h2 hQ hv3 hb e
  have h5 : (degreeClass G 5).card=1 := by rw [he,card_singleton]
  have ho := order_layers hc
  exact ⟨h5,by omega⟩

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.cubic_five_meets_all_free
#print axioms Main7A2.SixDensityLocal.cubic_free_pair_complete
#print axioms Main7A2.SixDensityLocal.cubic_free_neighbour_subset
#print axioms Main7A2.SixDensityLocal.two_two_cubic_five_unique
#print axioms Main7A2.SixDensityLocal.two_two_cubic_order_fourteen
