import Main7A2.Lean2R158AdjacentTerminal
import Main7A2.Lean1R143IndependentQ0PhysicalSets
import Main7A2.AuditR80R66AppendixPClosed

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_low_cap (hc : SevenCritical G) (hS : defectSum G≤2)
    (ha : (FiveVertices G).card=2) {q : V} (dq : G.degree q=7) :
    (lowHits G q).card≤2 := by
  by_contra hn
  have h := card_le_card (three_owner_large_low_subset hc hS dq (by omega))
  omega

theorem owner_slot_formula (hc : SevenCritical G) (hS : defectSum G≤2)
    (ha : (FiveVertices G).card=2) {v : V} (dv : G.degree v=5) :
    2*clmzCharge G v = ((fullNeighbours G v).card:ℚ)+((PNeighbours G v).card:ℚ)-2 := by
  have hC := r67_C_empty_low_excess hc hS
  have hgood : GoodFiveSlots G v=fullNeighbours G v := by
    apply Subset.antisymm (filter_subset _ _)
    intro q hq
    exact mem_filter.mpr ⟨hq,two_low_cap hc hS ha ((mem_fullNeighbours G v q).1 hq).2,by simp [hC]⟩
  have hmid : MidFiveSlots G v=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have h := two_low_cap hc hS ha ((mem_fullNeighbours G v q).1 (mem_filter.mp hq).1).2
    have h3 := (mem_filter.mp hq).2.1
    omega
  have hi := five_weighted_capacity_identity_R42 hc dv
    (fun z e dz => r44c_no_tight45 G hc hS dz dv e.symm)
  rw [r68_C_neighbours_empty hC v,card_empty,hgood,hmid,card_empty] at hi
  linarith

theorem owner_single_support (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y q : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5)
    (hq : q∈fullNeighbours G x) (hn : q∉fullNeighbours G y) :
    q∈ActualFiveReceivers G ∪ MixedOwned G := by
  classical
  obtain ⟨ex,dq⟩ := (mem_fullNeighbours G x q).1 hq
  have eny : ¬ G.Adj q y := fun ey => hn ((mem_fullNeighbours G y q).2 ⟨ey.symm,dq⟩)
  apply (single_owner_support_iff hc hS q).2
  refine ⟨dq,?_⟩
  have he : (FiveVertices G).filter (G.Adj q)={x} := by
    rw [hA]
    ext v
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨h,ev⟩
      rcases h with h|h
      · exact h
      · exact False.elim (eny (h ▸ ev))
    · intro h
      subst v
      exact ⟨.inl rfl,ex.symm⟩
  rw [he,card_singleton]

theorem two_owner_charge_ge_one (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5)
    (dy : G.degree y=5) (hxy : x≠y) (hind : ¬ G.Adj x y) :
    1≤clmzCharge G x := by
  classical
  let F := fullNeighbours G x
  let S := ThreeOwnerSixRow G x
  let P := PNeighbours G x
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair hxy]
  have hiso : ∀ v, G.Adj x v → G.degree v≠5 := by
    intro v e dv
    have hv : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
    rw [hA,mem_insert,mem_singleton] at hv
    rcases hv with h|h
    · exact e.ne h.symm
    · exact hind (h ▸ e)
  have h4 : ∀ v, G.Adj x v → G.degree v≠4 :=
    fun v e d => r44c_no_tight45 G hc hS d dx e.symm
  have hf := five_full_count_ge_two_R41 hc dx
  change 2≤F.card at hf
  have hpart := r68_five_six_full_partition hc dx h4 hiso
  change F.card+S.card=5 at hpart
  have hi := owner_slot_formula hc hS ha dx
  change 2*clmzCharge G x=(F.card:ℚ)+(P.card:ℚ)-2 at hi
  have hFQ : (2:ℚ)≤F.card := by exact_mod_cast hf
  have hPnon : (0:ℚ)≤P.card := by positivity
  by_cases hF2 : F.card=2
  · have hp := five_two_full_two_receivers hc dx hF2 h4
    have hpQ : (2:ℚ)≤P.card := by exact_mod_cast hp
    linarith
  by_cases hF3 : F.card=3
  · have hp : 0<P.card := by
      by_contra hn
      have hp0 : P=∅ := card_eq_zero.mp (by omega)
      let C := F∩fullNeighbours G y
      let M := F∩MixedOwned G
      have hcover : F⊆C∪M := by
        intro q hq
        by_cases h : q∈fullNeighbours G y
        · exact mem_union_left _ (mem_inter.mpr ⟨hq,h⟩)
        · rcases mem_union.mp (owner_single_support hc hS hA dx hq h) with hP|hM
          · have hP' : q∈P := mem_filter.mpr ⟨hP,((mem_fullNeighbours G x q).1 hq).1⟩
            rw [hp0] at hP'
            exact False.elim (notMem_empty q hP')
          · exact mem_union_right _ (mem_inter.mpr ⟨hq,hM⟩)
      have hcap := card_le_card hcover
      have hu := card_union_le C M
      have hc1 : C.card≤1 := three_owner_pair_strong_cap hc hS dx dy hxy hind
        (.inl (by change 2≤S.card; omega))
      have hm1 : M.card≤1 := three_owner_mixed_row_le_one hc hS dx hiso hF3
      omega
    have hpQ : (1:ℚ)≤P.card := by exact_mod_cast hp
    have hfQ : (F.card:ℚ)=3 := by exact_mod_cast hF3
    linarith
  have hfQ : (4:ℚ)≤F.card := by exact_mod_cast (show 4≤F.card by omega)
  linarith

theorem two_owner_profile (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5)
    (dy : G.degree y=5) (hxy : x≠y) (hind : ¬ G.Adj x y) :
    clmzCharge G x=1 ∧ clmzCharge G y=1 ∧
    ActualClean G=∅ ∧ PrivateQuarticSupports G=∅ ∧
    (fullNeighbours G x).card+(PNeighbours G x).card=4 ∧
    (fullNeighbours G y).card+(PNeighbours G y).card=4 := by
  have hx := two_owner_charge_ge_one hc hS hA dx dy hxy hind
  have hy := two_owner_charge_ge_one hc hS (by rwa [pair_comm]) dy dx hxy.symm (fun e => hind e.symm)
  have hb := r97_exact_ordinary_budget hc hS
  rw [hA,sum_pair hxy] at hb
  have hz : (0:ℚ)≤(ActualClean G).card := by positivity
  have hn : (0:ℚ)≤(PrivateQuarticSupports G).card := by positivity
  have hx1 : clmzCharge G x=1 := by linarith
  have hy1 : clmzCharge G y=1 := by linarith
  have hZ0 : ((ActualClean G).card:ℚ)=0 := by linarith
  have hN0 : ((PrivateQuarticSupports G).card:ℚ)=0 := by linarith
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair hxy]
  have hfx := owner_slot_formula hc hS ha dx
  have hfy := owner_slot_formula hc hS ha dy
  have hfxQ : ((fullNeighbours G x).card:ℚ)+(PNeighbours G x).card=4 := by linarith
  have hfyQ : ((fullNeighbours G y).card:ℚ)+(PNeighbours G y).card=4 := by linarith
  exact ⟨hx1,hy1,card_eq_zero.mp (by exact_mod_cast hZ0),card_eq_zero.mp (by exact_mod_cast hN0),
    by exact_mod_cast hfxQ,by exact_mod_cast hfyQ⟩

theorem owner_private_partition {x y : V} (hA : FiveVertices G={x,y}) (hxy : x≠y) :
    ActualFiveReceivers G=PNeighbours G x∪PNeighbours G y ∧
    Disjoint (PNeighbours G x) (PNeighbours G y) := by
  classical
  constructor
  · apply Subset.antisymm _ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro q hq
    obtain ⟨v,dv,hqF,_⟩ := Main7A2.Lean2R158.private_has_owner hq
    have hv : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
    rw [hA,mem_insert,mem_singleton] at hv
    rcases hv with hv|hv
    · subst v
      exact mem_union_left _ (mem_filter.mpr ⟨hq,((mem_fullNeighbours G x q).1 hqF).1⟩)
    · subst v
      exact mem_union_right _ (mem_filter.mpr ⟨hq,((mem_fullNeighbours G y q).1 hqF).1⟩)
  · apply disjoint_left.mpr
    intro q hqx hqy
    obtain ⟨v,dv,_,hL⟩ := Main7A2.Lean2R158.private_has_owner (mem_filter.mp hqx).1
    have ex := (mem_filter.mp hqx).2
    have ey := (mem_filter.mp hqy).2
    have hxA : x∈FiveVertices G := by rw [hA]; simp
    have hyA : y∈FiveVertices G := by rw [hA]; simp
    have dx := (mem_filter.mp hxA).2
    have dy := (mem_filter.mp hyA).2
    have hxL := (mem_lowHits G q x).2 ⟨ex.symm,by omega⟩
    have hyL := (mem_lowHits G q y).2 ⟨ey.symm,by omega⟩
    rw [hL,mem_singleton] at hxL hyL
    exact hxy (hxL.trans hyL.symm)

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.two_owner_profile
#print axioms Main7A2.Lean2R159.owner_private_partition
