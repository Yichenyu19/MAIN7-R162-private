import Main7A2.Lean2R158AdjacentTail

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem dedicated_three_common (hc : SevenCritical G) {x y : V}
    (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5)
    (hD : (Dedicated G x y).card=3) :
    ∀ q∈Dedicated G x y, lowHits G q={x,y} := by
  classical
  let D := Dedicated G x y
  have hL : GoodPairSlots G x y=D := eq_of_subset_of_card_le subset_union_left
    (by rw [hD]; exact r68c_nearGoodFiveFive_proved hc x y e dx dy)
  have hR : GoodPairSlots G y x=D := eq_of_subset_of_card_le subset_union_right
    (by rw [hD]; exact r68c_nearGoodFiveFive_proved hc y x e.symm dy dx)
  intro q hq
  have hqL : q∈GoodPairSlots G x y := hL.symm ▸ hq
  have hqR : q∈GoodPairSlots G y x := hR.symm ▸ hq
  have ey := ((mem_fullNeighbours G y q).1 (mem_filter.mp hqL).1).1
  have ex := ((mem_fullNeighbours G x q).1 (mem_filter.mp hqR).1).1
  exact subset_antisymm (mem_filter.mp hqL).2 (by
    intro v hv
    rcases mem_insert.mp hv with he|hv
    · subst v
      exact (mem_lowHits G q x).2 ⟨ex.symm,by omega⟩
    · have he := mem_singleton.mp hv
      subst v
      exact (mem_lowHits G q y).2 ⟨ey.symm,by omega⟩)

theorem pure_low_all_five {q : V} (hq : q∈PureOwned G) :
    lowHits G q⊆FiveVertices G := by
  intro v hv
  obtain ⟨ev,dv⟩ := (mem_lowHits G q v).1 hv
  have h0 := (mem_filter.mp (mem_filter.mp hq).1).2
  have dv5 : G.degree v=5 := by
    by_contra hn
    have hm : v∈(Low G).filter (G.Adj q) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ev⟩
    have hp := card_pos.mpr ⟨v,hm⟩
    rw [r35c_neighboursIn_card] at h0
    omega
  exact mem_filter.mpr ⟨mem_univ _,dv5⟩

theorem pair_alone_pure_eq {x y : V} (dx : G.degree x=5) (dy : G.degree y=5)
    (hA : FiveVertices G={x,y}) : PureOwned G=Dedicated G x y := by
  apply Subset.antisymm _ (dedicated_subset_pure dx dy)
  intro q hq
  have hL := pure_low_all_five hq
  rw [hA] at hL
  obtain ⟨v,dv,hv⟩ := pure_has_owner hq
  have hvA : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
  rw [hA,mem_insert,mem_singleton] at hvA
  rcases hvA with rfl|rfl
  · exact mem_union_right _ (mem_filter.mpr ⟨hv,by simpa [pair_comm] using hL⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hv,hL⟩)

theorem pair_alone_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5)
    (hA : FiveVertices G={x,y}) : False := by
  classical
  let D := Dedicated G x y
  let P := ActualFiveReceivers G
  let F := fullNeighbours G x
  let H := fullNeighbours G y
  let C := F.filter (G.Adj y)
  have hDlo := dedicated_card hc e dx dy
  change 3≤D.card at hDlo
  have hPeq := pair_alone_pure_eq dx dy hA
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair e.ne]
  have hb := r97_exact_ordinary_budget hc hS
  have hi := mixed_credit_sum hc hS
  rw [ha,hPeq] at hi
  have hZ : (0:ℚ)≤(ActualClean G).card := by positivity
  have hN : (0:ℚ)≤(PrivateQuarticSupports G).card := by positivity
  have hM : (0:ℚ)≤(MixedOwned G).card := by positivity
  have hDl : (3:ℚ)≤D.card := by exact_mod_cast hDlo
  have hbalance : (D.card:ℚ)+((MixedOwned G).card:ℚ)/2+
      ((ActualClean G).card:ℚ)+((PrivateQuarticSupports G).card:ℚ)/2=4 := by
    change ((Dedicated G x y).card:ℚ)+_+_+_=4
    linarith
  have hnat : 2*D.card+(MixedOwned G).card+2*(ActualClean G).card+(PrivateQuarticSupports G).card=8 := by
    have hh : (2:ℚ)*(D.card:ℚ)+((MixedOwned G).card:ℚ)+2*((ActualClean G).card:ℚ)+((PrivateQuarticSupports G).card:ℚ)=8 := by linarith
    exact_mod_cast hh
  have h4 := no_quartic_of_small_boundary hc hS (by omega)
  have hD3or4 : D.card=3 ∨ D.card=4 := by omega
  rcases hD3or4 with hD3|hD4
  · have hP0 : P=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hqD : q∈D := by
        change q∈Dedicated G x y
        rw [← hPeq]
        exact private_five_in_pure hq
      have hL := dedicated_three_common hc e dx dy hD3 q hqD
      obtain ⟨v,dv,hv,hL'⟩ := private_has_owner hq
      have h := congrArg Finset.card (hL.symm.trans hL')
      rw [card_pair e.ne,card_singleton] at h
      omega
    exact no_low_terminal hc hS h4 (r99_no_cubic_without_private_five hc hS hP0)
  have hz : (ActualClean G).card=0 := by omega
  have hn : (PrivateQuarticSupports G).card=0 := by omega
  have hm : MixedOwned G=∅ := card_eq_zero.mp (by omega)
  by_cases hp : P.card≤1
  · exact no_low_terminal hc hS h4
      (r99_no_cubic_single_private_five hc hS (card_eq_zero.mp hz) (card_eq_zero.mp hn) hp)
  have hFsub : F⊆D := by
    intro q hq
    have h := full_neighbour_owned dx hq
    rw [hm,union_empty,hPeq] at h
    exact h
  have hHsub : H⊆D := by
    intro q hq
    have h := full_neighbour_owned dy hq
    rw [hm,union_empty,hPeq] at h
    exact h
  have hFlo : 3≤F.card := (r68c_nearGoodFiveFive_proved hc y x e.symm dy dx).trans
    (card_le_card (show GoodPairSlots G y x⊆F from filter_subset _ _))
  have hHlo : 3≤H.card := (r68c_nearGoodFiveFive_proved hc x y e dx dy).trans
    (card_le_card (show GoodPairSlots G x y⊆H from filter_subset _ _))
  have hC : C=F∩H := by
    ext q
    simp only [C,mem_filter,mem_inter]
    constructor
    · rintro ⟨hf,ey⟩
      exact ⟨hf,(mem_fullNeighbours G y q).2 ⟨ey,((mem_fullNeighbours G x q).1 hf).2⟩⟩
    · rintro ⟨hf,hh⟩
      exact ⟨hf,((mem_fullNeighbours G y q).1 hh).1⟩
  have hU := card_le_card (union_subset hFsub hHsub)
  have hsum := card_union_add_card_inter F H
  rw [← hC] at hsum
  have hPsub : P⊆D := by
    intro q hq
    change q∈Dedicated G x y
    rw [← hPeq]
    exact private_five_in_pure hq
  have hCsub : C⊆D := fun q hq => hFsub (mem_filter.mp hq).1
  have hdis : Disjoint P C := by
    apply disjoint_left.mpr
    intro q hqP hqC
    obtain ⟨v,dv,_,hL⟩ := private_has_owner hqP
    have ex := ((mem_fullNeighbours G x q).1 (mem_filter.mp hqC).1).1
    have ey := (mem_filter.mp hqC).2
    have hx := (mem_lowHits G q x).2 ⟨ex.symm,by omega⟩
    have hy := (mem_lowHits G q y).2 ⟨ey.symm,by omega⟩
    rw [hL,mem_singleton] at hx hy
    exact e.ne (hx.trans hy.symm)
  have hcap := card_le_card (union_subset hPsub hCsub)
  rw [card_union_of_disjoint hdis,hD4] at hcap
  have hC2 : C.card=2 := by omega
  have hP2 : P.card=2 := by omega
  have hF3 : F.card=3 := by omega
  have hH3 : H.card=3 := by omega
  exact adjacent_tail_of_counts hc hS e dx dy h4 hz hP2 hF3 hH3
    (by change C.card=_; omega) (by omega)

end Main7A2.Lean2R158
#print axioms Main7A2.Lean2R158.pair_alone_impossible
