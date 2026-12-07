import Main7A2.Lean0R160CubicAtMostOne

open Main7 Finset Main7.ProperEdgeColouring Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.AuditReceiver
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean0R160
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The one-cubic case needs no strengthened entire-palette
receiver theorem: two exterior nonreceivers cannot coexist with
the unique private quartic receiver. -/
theorem one_cubic_two_private_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    (hz : (ActualClean G).card=0)
    (hp : (ActualFiveReceivers G).card=1)
    (hn : (PrivateQuarticSupports G).card=1)
    (hg : (degreeClass G 3).card=1) : False := by
  classical
  obtain ⟨x,hxset⟩ := card_eq_one.mp hg
  have hx : G.degree x=3 := (mem_degreeClass G x 3).1 (by rw [hxset]; simp)
  obtain ⟨y,hyN⟩ := card_pos.mp (show 0<(G.neighborFinset x).card by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx]; omega)
  have e := (G.mem_neighborFinset x y).1 hyN
  have hy := r68_cubic_neighbours_full hc hS hx e
  have hyL : y∈privateCubicSupports G := by
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_degreeClass G y 7).2 hy,?_⟩,?_⟩
    · rw [r35c_neighboursIn_card,hxset,filter_singleton,if_pos e.symm,card_singleton]
      norm_num
    · rw [r67_C_empty_low_excess hc hS]; simp
  obtain ⟨_,hall,_,_⟩ := Main7A2.Lean0R159.two_private_receiver_structure hc hS hz hp hn
  obtain ⟨q,hqset⟩ := card_eq_one.mp hn
  have hq : q∈PrivateQuarticSupports G := by rw [hqset]; simp
  have eq := hall y hyL q (mem_union_right _ hq)
  obtain ⟨_,dq,a,da,hqL⟩ := mem_filter.mp hq
  have hqZ : q∉ActualClean G := by rw [card_eq_zero.mp hz]; simp
  have hqP : q∉ActualFiveReceivers G := fun h =>
    disjoint_left.mp r76_quartic_receiver_disjoint (mem_union_right _ h) hq
  have hqx : q≠x := by intro h; rw [h,hx] at dq; omega
  have hnx : ¬ G.Adj x q := by
    intro ex
    have h := (mem_lowHits G q x).2 ⟨ex.symm,by omega⟩
    rw [hqL,mem_singleton] at h
    rw [h,da] at hx
    omega
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨γ,hpx,hpy⟩ := exists_shared_colour hc e hx hy φ
  let N := (G.neighborFinset y).erase x
  let R := R66Receivers G
  let S := (G.neighborFinset x).erase y
  let B := N \ (S∪R)
  have hN : N.card=6 := by
    dsimp [N]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 e.symm),SimpleGraph.card_neighborFinset_eq_degree,hy]
  have hS2 : S.card=2 := by
    dsimp [S]
    rw [card_erase_of_mem hyN,SimpleGraph.card_neighborFinset_eq_degree,hx]
  have hR : R.card≤2 := by
    change (ActualClean G∪ActualFiveReceivers G∪PrivateQuarticSupports G).card≤2
    rw [card_eq_zero.mp hz,empty_union]
    have h := card_union_le (ActualFiveReceivers G) (PrivateQuarticSupports G)
    omega
  have hB : 2≤B.card := by
    have h := card_sdiff_add_card_inter N (S∪R)
    have h' := card_le_card (inter_subset_right : N∩(S∪R)⊆S∪R)
    have h'' := card_union_le S R
    change B.card + _ = N.card at h
    omega
  have data (w : V) (hw : w∈B) :
      w≠x ∧ G.Adj y w ∧ ¬G.Adj x w ∧ w∉R := by
    obtain ⟨hwN,hwU⟩ := mem_sdiff.mp hw
    obtain ⟨hwx,hwN⟩ := mem_erase.mp hwN
    have eyw := (G.mem_neighborFinset y w).1 hwN
    refine ⟨hwx,eyw,?_,fun h => hwU (mem_union_right _ h)⟩
    intro exw
    exact hwU (mem_union_left _ (mem_erase.mpr ⟨eyw.ne.symm,(G.mem_neighborFinset x w).2 exw⟩))
  let stem (w : V) (hw : w∈B) : (FanRoot G x y).Adj y w :=
    (fanRoot_adj_of_ne (data w hw).2.1.symm (data w hw).1 (data w hw).2.1.ne.symm).symm
  have six (w : V) (hw : w∈B) (hf : φ.colour (stem w hw)≠γ) : G.degree w=6 := by
    have hmax := hc.max_degree_le w
    have hnotlow : ¬ G.degree w≤5 := by
      intro h
      exact hf (second_low_stem_gamma hc e hx hy h (data w hw).1 φ γ hpx hpy (stem w hw))
    by_contra h6
    have h7 : G.degree w=7 := by omega
    have hnZ : w∉ActualClean G := fun h => (data w hw).2.2.2 (mem_union_left _ (mem_union_left _ h))
    have hnP : w∉ActualFiveReceivers G := fun h => (data w hw).2.2.2 (mem_union_left _ (mem_union_right _ h))
    obtain ⟨A,_,hL⟩ := General.nonreceiver_retained_arm hc e hx hy h7 (data w hw).2.1
      (data w hw).1 (data w hw).2.2.1 hnZ hnP φ γ hpx hpy (stem w hw) hf
    have hmin := r68_ordinary_min_degree hc hS A.z
    have h3 : G.degree A.z≠3 := by
      intro h
      have hmem := (mem_degreeClass G A.z 3).2 h
      rw [hxset,mem_singleton] at hmem
      exact A.hxz hmem.symm
    have h4 : G.degree A.z=4 := by have h := A.hz; omega
    exact (data w hw).2.2.2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h7,A.z,h4,hL⟩))
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u}:Finset V).card<B.card by simp; omega)
  have huv : u≠v := fun h => hvn (by simp [h])
  have h6cap := r74_cubic_support_six_capacity hc hyL
  rw [r35c_neighboursIn_card] at h6cap
  have notboth (u v : V) (hu : u∈B) (hv : v∈B) (huv : u≠v)
      (hfu : φ.colour (stem u hu)≠γ) (hfv : φ.colour (stem v hv)≠γ) : False := by
    have hs : ({u,v}:Finset V)⊆(degreeClass G 6).filter (G.Adj y) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with hz|hz
      · subst z
        exact mem_filter.mpr ⟨(mem_degreeClass G u 6).2 (six u hu hfu),(data u hu).2.1⟩
      · subst z
        exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 (six v hv hfv),(data v hv).2.1⟩
    have h := card_le_card hs
    rw [card_pair huv] at h
    omega
  have finish (u v : V) (hu : u∈B) (hv : v∈B)
      (hfu : φ.colour (stem u hu)≠γ) (hfv : φ.colour (stem v hv)=γ) : False := by
    let f : (FanRoot G x y).Adj y q := (fanRoot_adj_of_ne eq.symm hqx eq.ne.symm).symm
    have hqv : q≠v := by
      intro h
      exact (data v hv).2.2.2 (h ▸ (show q∈R from mem_union_right _ hq))
    have hf : φ.colour f≠γ := fun h => φ.proper f (stem v hv) hqv (h.trans hfv.symm)
    obtain ⟨A,hAw,_⟩ := General.nonreceiver_retained_arm hc e hx hy dq eq hqx hnx hqZ hqP φ γ hpx hpy f hf
    have hstem : φ.colour A.stem≠γ := by
      have he : φ.colour A.stem=φ.colour f := by
        rcases A with ⟨w,z,h1,h2,h3,h4,st,lg⟩
        dsimp at hAw
        subst w
        rfl
      exact he.trans_ne hf
    exact General.six_stem_excludes_arm hc e hx hy φ γ hpx hpy A hstem
      (six u hu hfu) (stem u hu) hfu
  by_cases huγ : φ.colour (stem u hu)=γ
  · have hvγ : φ.colour (stem v hv)≠γ := fun h => φ.proper (stem u hu) (stem v hv) huv (huγ.trans h.symm)
    exact finish v u hv hu hvγ huγ
  · by_cases hvγ : φ.colour (stem v hv)=γ
    · exact finish u v hu hv huγ hvγ
    · exact notboth u v hu hv huv huγ hvγ

end Main7A2.Lean0R160
#print axioms Main7A2.Lean0R160.one_cubic_two_private_impossible
