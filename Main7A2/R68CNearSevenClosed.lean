import Main7A2.R68CNearSevenCaseTwoTwo
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- All four nonroot neighbours of the five-degree centre are
full. At most one need be discarded. -/
theorem all_full_good (hF : EdgeMinimalObstruction G 7)
    (hfull : ∀ z, G.Adj y z → z ≠ x → G.degree z = 7) :
    3 ≤ (GoodSevenSlots G y x).card := by
  classical
  obtain ⟨φ⟩ := hF.colour_delete_edge R.edge
  obtain ⟨γ,hγ⟩ := AuditGeneralPalette.near_common_unique hF.uncolourable R.edge
    (by rw [R.dx,R.dy]) φ
  have hmem : γ ∈ AuditGeneralPalette.commonPresent φ := by rw [hγ]; simp
  let T : Table G x y := ⟨φ,γ,(mem_filter.mp hmem).2.1,(mem_filter.mp hmem).2.2⟩
  let A := (G.neighborFinset y).erase x
  have hAx : x ∈ G.neighborFinset y := (G.mem_neighborFinset y x).2 R.edge.symm
  have hcard : A.card = 4 := by
    dsimp [A]
    rw [card_erase_of_mem hAx,SimpleGraph.card_neighborFinset_eq_degree,R.dy]
  have hnonroot {z : V} (f : (FanRoot G x y).Adj y z) : z ≠ x := by
    intro h
    subst z
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hA {z : V} (f : (FanRoot G x y).Adj y z) : z ∈ A :=
    mem_erase.mpr ⟨hnonroot f,(G.mem_neighborFinset y z).2 (fanRoot_adj_iff.mp f).1⟩
  by_cases hbad : ∃ (z0 : V) (f0 : (FanRoot G x y).Adj y z0),
      T.col.colour f0 ≠ T.gamma ∧ z0 ∉ GoodSevenSlots G y x
  · obtain ⟨z0,f0,hf0,hbad0⟩ := hbad
    have hz0x := hnonroot f0
    have hz0 := hfull z0 (fanRoot_adj_iff.mp f0).1 hz0x
    obtain ⟨t0,ht0y,ht0x,et0,ht0⟩ :
        ∃ t0, t0 ≠ y ∧ t0 ≠ x ∧ G.Adj z0 t0 ∧ G.degree t0 ≤ 5 := by
      by_contra hn
      apply hbad0
      refine mem_filter.mpr ⟨(G.mem_neighborFinset y z0).2 (fanRoot_adj_iff.mp f0).1,hz0x,hz0,?_⟩
      intro t hty htx et
      by_contra h
      exact hn ⟨t,hty,htx,et,by omega⟩
    let g0 : (FanRoot G x y).Adj z0 t0 :=
      (fanRoot_adj_of_ne et0.symm ht0x ht0y).symm
    have hsub : A.erase z0 ⊆ GoodSevenSlots G y x := by
      intro z hzmem
      obtain ⟨hzz0,hzA⟩ := mem_erase.mp hzmem
      obtain ⟨hzx,hzN⟩ := mem_erase.mp hzA
      have ez := (G.mem_neighborFinset y z).1 hzN
      have hz := hfull z ez hzx
      let f : (FanRoot G x y).Adj y z :=
        (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
      refine mem_filter.mpr ⟨hzN,hzx,hz,?_⟩
      intro t hty htx et
      by_contra h
      have ht : G.degree t ≤ 5 := by omega
      let g : (FanRoot G x y).Adj z t :=
        (fanRoot_adj_of_ne et.symm htx hty).symm
      by_cases hf : T.col.colour f = T.gamma
      · exact noncommon_common_bad_impossible R hF.uncolourable T hz0x hzx ht0x ht0y htx hty
          hzz0 hz0 hz ht0 ht f0 g0 f g hf0 hf
      · exact two_noncommon_bad_impossible R hF.uncolourable T hz0x hzx ht0x ht0y htx hty
          hzz0 hz0 hz ht0 ht f0 g0 f g hf0 hf
    have hc := card_le_card hsub
    rw [card_erase_of_mem (hA f0),hcard] at hc
    omega
  · obtain ⟨q,fq,hfq⟩ := T.col.exists_colour_of_not_missing T.py
    have hsub : A.erase q ⊆ GoodSevenSlots G y x := by
      intro z hzmem
      obtain ⟨hzq,hzA⟩ := mem_erase.mp hzmem
      obtain ⟨hzx,hzN⟩ := mem_erase.mp hzA
      have ez := (G.mem_neighborFinset y z).1 hzN
      let f : (FanRoot G x y).Adj y z :=
        (fanRoot_adj_of_ne ez.symm hzx ez.ne.symm).symm
      have hf : T.col.colour f ≠ T.gamma := fun h => T.col.proper f fq hzq (h.trans hfq.symm)
      by_contra hn
      exact hbad ⟨z,f,hf,hn⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem (hA fq),hcard] at hc
    omega

end Main7A2.AuditSpecial.NearSeven

namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r68c_nearGoodFiveFive_proved (hc : SevenCritical G) : NearGoodFiveFive G := by
  classical
  intro x y e hx hy
  let R : NearSeven.Root G x y := ⟨e,hx,hy⟩
  have hF : EdgeMinimalObstruction G 7 := by
    refine ⟨hc.no_seven_colour,?_⟩
    intro J hJ
    have hn := not_le_of_gt hJ
    change ¬ (∀ ⦃v w : V⦄, G.Adj v w → J.Adj v w) at hn
    push Not at hn
    obtain ⟨v,w,ev,hnJ⟩ := hn
    apply (hc.edge_deletion_seven_colour ev).mono
    intro a b eab
    refine SimpleGraph.deleteEdges_adj.mpr ⟨hJ.le eab,?_⟩
    intro hm
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hm) with h | h
    · exact hnJ (h.1 ▸ h.2 ▸ eab)
    · exact hnJ (h.2 ▸ h.1 ▸ eab.symm)
  have hgood : 3 ≤ (NearSeven.GoodSevenSlots G y x).card := by
    by_cases h : ∃ z, G.Adj y z ∧ z ≠ x ∧ G.degree z < 7
    · obtain ⟨z,ez,hzx,hz⟩ := h
      exact NearSeven.extra_nonfull_good R hF hc.max_degree_le ez hzx hz
    · exact NearSeven.all_full_good R hF (fun z ez hzx => by
        have hu := hc.max_degree_le z
        by_contra hn
        exact h ⟨z,ez,hzx,by omega⟩)
  have hsub : NearSeven.GoodSevenSlots G y x ⊆ GoodPairSlots G x y := by
    intro w hw
    obtain ⟨hwN,hwx,hw7,hwgood⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨(mem_fullNeighbours G y w).2 ⟨(G.mem_neighborFinset y w).1 hwN,hw7⟩,?_⟩
    intro z hz
    obtain ⟨ez,hz5⟩ := (mem_lowHits G w z).1 hz
    simp only [mem_insert,mem_singleton]
    by_contra hn
    push Not at hn
    have hh := hwgood z hn.2 hn.1 ez
    omega
  exact hgood.trans (card_le_card hsub)

end Main7A2
#print axioms Main7A2.AuditSpecial.NearSeven.all_full_good
#print axioms Main7A2.r68c_nearGoodFiveFive_proved
