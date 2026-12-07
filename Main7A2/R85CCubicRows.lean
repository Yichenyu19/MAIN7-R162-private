import Main7A2.R84CTwoTwoUniqueCubic
import Main7A2.AuditR102TwoStrongUnconditional
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem full_split (hc : SixCritical G) :
    degreeClass G 6 = TwoSupports G ∪ CleanSix G ∪ FreeFull G := by
  ext q
  simp only [FreeFull,mem_union,mem_sdiff]
  constructor
  · intro h
    by_cases h' : q∈TwoSupports G ∨ q∈CleanSix G
    · exact Or.inl h'
    · exact Or.inr ⟨h,h'⟩
  · rintro ((h|h)|h)
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp h
      exact (mem_degreeClass G q 6).2 (two_owner_full hc ha e)
    · exact (mem_filter.mp h).1
    · exact h.1

theorem cubic_five_neighbour (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v : V} (hv : G.degree v=3) :
    ∃ b, G.Adj b v ∧ G.degree b=5 := by
  classical
  obtain ⟨_,_,hF,hvF⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  let N := G.neighborFinset v
  let Q := N.filter (fun q => G.degree q=6)
  have hN : N.card=3 := by rw [SimpleGraph.card_neighborFinset_eq_degree,hv]
  have hQ2 : Q.card=2 := by change Q=FreeFull G at hvF; rw [hvF,hF]
  obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card (show Q.card<N.card by omega)
  have e := (G.mem_neighborFinset v b).1 hb
  have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
  have hs := (edge_minimal hc).adj_degree_sum_ge e
  exact ⟨b,e.symm,by have := hc.degree_le_six b; omega⟩

theorem two_support_avoids_cubic_full (hc : SixCritical G)
    {v : V} (hv : G.degree v=3) {q f : V}
    (hq : q∈TwoSupports G) (ef : G.Adj f v) (hf : G.degree f=6) : ¬ G.Adj q f := by
  intro e
  obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
  have hq6 := two_owner_full hc ha ea
  have haf : a≠f := by intro h; rw [h,hf] at ha; omega
  have hav : a≠v := by intro h; rw [h,hv] at ha; omega
  have hqv : q≠v := by intro h; rw [h,hv] at hq6; omega
  have h := two_remote_degree hc ha ea e ef haf hav hqv
  omega

theorem cubic_free_clean_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v : V} (hv : G.degree v=3) {q : V} (hq : q∈FreeFull G) :
    3≤neighboursIn G (CleanSix G) q := by
  classical
  obtain ⟨_,_,hF,hrow⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  have hq' := mem_filter.mp (hrow.symm ▸ hq)
  have eqv := ((G.mem_neighborFinset v q).1 hq'.1).symm
  let T := (G.neighborFinset q).filter (fun w => G.degree w=6 ∧ w≠v)
  have ht : 4≤T.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six eqv
    change 7≤G.degree v+T.card at h
    omega
  have hs : T ⊆ (CleanSix G).filter (G.Adj q) ∪ (FreeFull G).erase q := by
    intro w hw
    obtain ⟨hwN,hw6,_⟩ := mem_filter.mp hw
    have e := (G.mem_neighborFinset q w).1 hwN
    have hm := (mem_degreeClass G w 6).2 hw6
    rw [full_split hc] at hm
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact False.elim (two_support_avoids_cubic_full hc hv hm eqv hq'.2 e.symm)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,e⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨e.ne.symm,hm⟩)
  have hh := card_le_card hs
  have hb := card_union_le ((CleanSix G).filter (G.Adj q)) ((FreeFull G).erase q)
  rw [card_erase_of_mem hq,hF] at hb
  rw [r35c_neighboursIn_card]
  omega

theorem cubic_five_clean_row (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    2≤neighboursIn G (CleanSix G) b := by
  classical
  obtain ⟨_,_,hF,_⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  let T := (G.neighborFinset b).filter (fun w => G.degree w=6 ∧ w≠v)
  have ht : 4≤T.card := by
    have h := (edge_minimal hc).vizing_adjacency hc.degree_le_six e
    change 7≤G.degree v+T.card at h
    omega
  have hs : T ⊆ (CleanSix G).filter (G.Adj b) ∪ FreeFull G := by
    intro w hw
    obtain ⟨hwN,hw6,_⟩ := mem_filter.mp hw
    have ebw := (G.mem_neighborFinset b w).1 hwN
    have hm := (mem_degreeClass G w 6).2 hw6
    rw [full_split hc] at hm
    rcases mem_union.mp hm with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · exact False.elim (five_avoids_two_support hc hb hm ebw)
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,ebw⟩)
    · exact mem_union_right _ hm
  have hh := card_le_card hs
  have hB := card_union_le ((CleanSix G).filter (G.Adj b)) (FreeFull G)
  rw [hF] at hB
  rw [r35c_neighboursIn_card]
  omega

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.full_split
#print axioms Main7A2.SixDensityLocal.cubic_five_neighbour
#print axioms Main7A2.SixDensityLocal.two_support_avoids_cubic_full
#print axioms Main7A2.SixDensityLocal.cubic_free_clean_row
#print axioms Main7A2.SixDensityLocal.cubic_five_clean_row
