import Main7A2.R81CThreeTwoClosed
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def FreeFull (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  degreeClass G 6 \ (TwoSupports G ∪ CleanSix G)

theorem free_full_card (hc : SixCritical G) :
    (FreeFull G).card+2*(degreeClass G 2).card+(CleanSix G).card=(degreeClass G 6).card := by
  have hs : TwoSupports G ∪ CleanSix G ⊆ degreeClass G 6 := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨a,ha,e⟩ := two_support_mem.mp h
      exact (mem_degreeClass G q 6).2 (two_owner_full hc ha e)
    · exact (mem_filter.mp h).1
  have h := card_sdiff_add_card_eq_card hs
  rw [card_union_of_disjoint (two_support_clean_disjoint hc),two_support_card hc] at h
  change (FreeFull G).card+(2*(degreeClass G 2).card+(CleanSix G).card)=(degreeClass G 6).card at h
  omega

theorem other_low_full_subset (hc : SixCritical G) {v : V}
    (hv : 3≤G.degree v) (hv' : G.degree v≤4) :
    ((G.neighborFinset v).filter (fun q => G.degree q=6)) ⊆ FreeFull G := by
  intro q hq
  obtain ⟨hqN,hq6⟩ := mem_filter.mp hq
  have e := (G.mem_neighborFinset v q).1 hqN
  refine mem_sdiff.mpr ⟨(mem_degreeClass G q 6).2 hq6,?_⟩
  intro h
  rcases mem_union.mp h with h | h
  · obtain ⟨a,ha,ea⟩ := two_support_mem.mp h
    have he := two_owner_private hc ha ea.symm e.symm (by omega)
    rw [he,ha] at hv
    omega
  · have hh := (mem_filter.mp h).2 v e.symm
    omega

theorem two_two_other_low_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v : V} (hv : 3≤G.degree v) (hv' : G.degree v≤4) :
    (degreeClass G 6).card=10 ∧ (CleanSix G).card=4 ∧
      (FreeFull G).card=2 ∧
      ((G.neighborFinset v).filter (fun q => G.degree q=6))=FreeFull G := by
  have hc4 := two_clean_four hc (by omega)
  have hfree := free_full_card hc
  have hs := other_low_full_subset hc hv hv'
  have hn := full_neighbours_two hc v
  have hle := card_le_card hs
  have hF : (FreeFull G).card=2 := by omega
  exact ⟨by omega,by omega,hF,eq_of_subset_of_card_le hs (by omega)⟩

/-- If two two-owners coexist with a cubic, the cubic is the only
remaining low owner. Its two available full supports are private. -/
theorem two_two_cubic_unique (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v : V} (hv : G.degree v=3) :
    ∀ w, 3≤G.degree w → G.degree w≤4 → w=v := by
  classical
  obtain ⟨_,_,hF,hvF⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  have hdeg := hc.degree_le_six
  have hB : ∃ b, G.Adj b v ∧ G.degree b=5 := by
    let N := G.neighborFinset v
    let Q := N.filter (fun q => G.degree q=6)
    have hN : N.card=3 := by rw [SimpleGraph.card_neighborFinset_eq_degree,hv]
    have hQ2 : Q.card=2 := by change Q=FreeFull G at hvF; rw [hvF,hF]
    obtain ⟨b,hb,hbn⟩ := exists_mem_notMem_of_card_lt_card (show Q.card<N.card by omega)
    have e := (G.mem_neighborFinset v b).1 hb
    have hb6 : G.degree b≠6 := fun h => hbn (mem_filter.mpr ⟨hb,h⟩)
    have hs := (edge_minimal hc).adj_degree_sum_ge e
    exact ⟨b,e.symm,by have := hdeg b; omega⟩
  obtain ⟨b,eb,hb⟩ := hB
  intro w hw hw'
  obtain ⟨_,_,_,hwF⟩ := two_two_other_low_profile hc h2 hQ hw hw'
  obtain ⟨q,hq⟩ := card_pos.mp (show 0<(FreeFull G).card by omega)
  have hvq := mem_filter.mp (hvF.symm ▸ hq)
  have hwq := mem_filter.mp (hwF.symm ▸ hq)
  exact three_with_five_private hc hv hb eb hvq.2
    ((G.mem_neighborFinset v q).1 hvq.1) ((G.mem_neighborFinset w q).1 hwq.1).symm hw'

theorem two_two_cubic_profile (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    (h3 : 0<(degreeClass G 3).card) :
    (degreeClass G 3).card=1 ∧ (degreeClass G 4).card=0 ∧ (degreeClass G 6).card=10 := by
  obtain ⟨v,hv⟩ := card_pos.mp h3
  have hv3 := (mem_degreeClass G v 3).1 hv
  have hu := two_two_cubic_unique hc h2 hQ hv3
  have h3le : (degreeClass G 3).card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have hx3 := (mem_degreeClass G x 3).1 hx
    have hy3 := (mem_degreeClass G y 3).1 hy
    exact (hu x (by omega) (by omega)).trans (hu y (by omega) (by omega)).symm
  have h4 : (degreeClass G 4).card=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hw4 := (mem_degreeClass G w 4).1 hw
    have he := hu w (by omega) (by omega)
    rw [he,hv3] at hw4
    omega
  exact ⟨by omega,h4,(two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)).1⟩

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.free_full_card
#print axioms Main7A2.SixDensityLocal.other_low_full_subset
#print axioms Main7A2.SixDensityLocal.two_two_other_low_profile
#print axioms Main7A2.SixDensityLocal.two_two_cubic_unique
#print axioms Main7A2.SixDensityLocal.two_two_cubic_profile
