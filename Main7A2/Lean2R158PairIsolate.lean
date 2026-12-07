import Main7A2.Lean2R158PairAlone

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R158
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem pair_plus_isolate_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y z : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5)
    (dz : G.degree z=5) (hzx : z≠x) (hzy : z≠y)
    (hiso : ∀ v, G.Adj z v → G.degree v≠5)
    (hB : FiveVertices G\({x,y}:Finset V)={z}) : False := by
  classical
  let A := FiveVertices G
  let D := Dedicated G x y
  let F := fullNeighbours G z
  let P := ActualFiveReceivers G
  have hxy : ({x,y}:Finset V)⊆A := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact mem_filter.mpr ⟨mem_univ _,dx⟩
    · exact mem_filter.mpr ⟨mem_univ _,dy⟩
  have ha := card_sdiff_add_card_eq_card hxy
  rw [hB,card_singleton,card_pair e.ne] at ha
  have ha3 : A.card=3 := by omega
  have hcB := pair_coverage_bound hc hS e dx dy
  dsimp only at hcB
  rw [hB] at hcB
  have hDlo := dedicated_card hc e dx dy
  have hr := singleton_coverage_margin_rigidity hc hS dz hiso
  have hb := r97_exact_ordinary_budget hc hS
  have hZ : (0:ℚ)≤(ActualClean G).card := by positivity
  have hN : (0:ℚ)≤(PrivateQuarticSupports G).card := by positivity
  have hDloQ : (3:ℚ)≤D.card := by exact_mod_cast hDlo
  have hD3Q : (D.card:ℚ)=3 := by change ((Dedicated G x y).card:ℚ)=3; linarith [hr.1]
  have hD3 : D.card=3 := by exact_mod_cast hD3Q
  have hcov : CoverageSurplus (G:=G) {z}=1 := by linarith [hr.1,hD3Q]
  obtain ⟨_,hF2,hP2⟩ := hr.2 hcov
  have hN0 : (PrivateQuarticSupports G).card=0 := by
    have h : ((PrivateQuarticSupports G).card:ℚ)=0 := by linarith [hcB,hr.1,hDloQ]
    exact_mod_cast h
  have hZ0 : (ActualClean G).card=0 := by
    have h : ((ActualClean G).card:ℚ)=0 := by linarith [hcB,hr.1,hDloQ]
    exact_mod_cast h
  have hsig : (∑ v∈A,clmzCharge G v)=2 := by
    have hN' : ((PrivateQuarticSupports G).card:ℚ)=0 := by exact_mod_cast hN0
    have hZ' : ((ActualClean G).card:ℚ)=0 := by exact_mod_cast hZ0
    linarith
  have hPF : PNeighbours G z=F :=
    eq_of_subset_of_card_le (r106_private_subset z) (by rw [hP2,hF2])
  have hFpriv (q : V) (hq : q∈F) : q∈P ∧ lowHits G q={z} := by
    have hp : q∈PNeighbours G z := hPF.symm ▸ hq
    obtain ⟨hqP,ez⟩ := mem_filter.mp hp
    obtain ⟨v,dv,hv,hL⟩ := private_has_owner hqP
    have hzL := (mem_lowHits G q z).2 ⟨ez.symm,by omega⟩
    rw [hL,mem_singleton] at hzL
    exact ⟨hqP,by rw [hL,hzL]⟩
  have hDcommon := dedicated_three_common hc e dx dy hD3
  have hDF : Disjoint D F := by
    apply disjoint_left.mpr
    intro q hqD hqF
    have h := congrArg Finset.card ((hDcommon q hqD).symm.trans (hFpriv q hqF).2)
    rw [card_pair e.ne,card_singleton] at h
    omega
  have hU : D∪F⊆PureOwned G :=
    union_subset (dedicated_subset_pure dx dy) (fun q hq => private_five_in_pure (hFpriv q hq).1)
  have hUcard : (D∪F).card=5 := by rw [card_union_of_disjoint hDF,hD3,hF2]
  have hPlo := card_le_card hU
  rw [hUcard] at hPlo
  have hi := mixed_credit_sum hc hS
  change (∑ v∈A,clmzCharge G v)+(A.card:ℚ)=_ at hi
  rw [hsig,ha3] at hi
  have hPloQ : (5:ℚ)≤(PureOwned G).card := by exact_mod_cast hPlo
  have hMnon : (0:ℚ)≤(MixedOwned G).card := by positivity
  have hPure5 : (PureOwned G).card=5 := by
    have h : ((PureOwned G).card:ℚ)=5 := by linarith
    exact_mod_cast h
  have hM0 : MixedOwned G=∅ := by
    apply card_eq_zero.mp
    have h : ((MixedOwned G).card:ℚ)=0 := by
      have h' : ((PureOwned G).card:ℚ)=5 := by exact_mod_cast hPure5
      linarith
    exact_mod_cast h
  have hPure : PureOwned G=D∪F := (eq_of_subset_of_card_le hU (by rw [hUcard,hPure5])).symm
  have hPsub : P⊆F := by
    intro q hq
    have h := private_five_in_pure hq
    rw [hPure] at h
    rcases mem_union.mp h with h|h
    · obtain ⟨v,dv,hv,hL⟩ := private_has_owner hq
      have hcard := congrArg Finset.card ((hDcommon q h).symm.trans hL)
      rw [card_pair e.ne,card_singleton] at hcard
      omega
    · exact h
  have hPeq : P=F := Subset.antisymm hPsub (fun q hq => (hFpriv q hq).1)
  have hp2 : P.card=2 := by rw [hPeq,hF2]
  have hrow (v : V) (dv : G.degree v=5) (hvn : v≠z) :
      fullNeighbours G v⊆D := by
    intro q hq
    have h := full_neighbour_owned dv hq
    rw [hM0,union_empty,hPure] at h
    rcases mem_union.mp h with h|h
    · exact h
    · have he := ((mem_fullNeighbours G v q).1 hq).1
      have hh := (mem_lowHits G q v).2 ⟨he.symm,by omega⟩
      rw [(hFpriv q h).2,mem_singleton] at hh
      exact False.elim (hvn hh)
  have hFx : fullNeighbours G x=D := by
    apply Subset.antisymm (hrow x dx hzx.symm)
    intro q hq
    have hxL : x∈lowHits G q := by rw [hDcommon q hq]; simp
    exact (mem_fullNeighbours G x q).2 ⟨((mem_lowHits G q x).1 hxL).1.symm,(dedicated_spec dx dy hq).1⟩
  have hFy : fullNeighbours G y=D := by
    apply Subset.antisymm (hrow y dy hzy.symm)
    intro q hq
    have hyL : y∈lowHits G q := by rw [hDcommon q hq]; simp
    exact (mem_fullNeighbours G y q).2 ⟨((mem_lowHits G q y).1 hyL).1.symm,(dedicated_spec dx dy hq).1⟩
  have hC : (fullNeighbours G x).filter (G.Adj y)=D := by
    rw [hFx]
    apply Subset.antisymm (filter_subset _ _)
    intro q hq
    have hyL : y∈lowHits G q := by rw [hDcommon q hq]; simp
    exact mem_filter.mpr ⟨hq,((mem_lowHits G q y).1 hyL).1.symm⟩
  have h4 := no_quartic_of_small_boundary hc hS (by simp [hN0,hM0])
  exact adjacent_tail_of_counts hc hS e dx dy h4 hZ0 hp2
    (by rw [hFx,hD3]) (by rw [hFy,hD3]) (by rw [hC,hD3]; exact ha3.symm) (by change A.card≤3; omega)

/-- Exact graph-level R145 package 06, all three branches. -/
theorem adjacent_five_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (e : G.Adj x y) (dx : G.degree x=5) (dy : G.degree y=5) : False := by
  classical
  let A := FiveVertices G
  let B := A\({x,y}:Finset V)
  have hBiso : B⊆IsolatedFiveOwners (G:=G) := by
    intro z hz
    obtain ⟨hzA,hzn⟩ := mem_sdiff.mp hz
    have dz := (mem_filter.mp hzA).2
    have hzx : z≠x := fun h => hzn (by simp [h])
    have hzy : z≠y := fun h => hzn (by simp [h])
    refine mem_filter.mpr ⟨hzA,?_⟩
    intro v ev dv
    have hvx : v≠x := by
      intro h
      subst v
      exact hzy (r100_ordinary_five_matching hc hS dz dx dy ev.symm e)
    have hvy : v≠y := by
      intro h
      subst v
      exact hzx (r100_ordinary_five_matching hc hS dz dy dx ev.symm e.symm)
    exact two_pairs_impossible hc hS e ev dx dy dz dv hzx.symm hvx.symm hzy.symm hvy.symm
  have hBsmall : B.card≤1 := by
    by_contra hn
    have hcov := coverage_surplus_ge_three_halves hc hS hBiso (by omega : 2≤B.card)
    have hpair := pair_coverage_bound hc hS e dx dy
    dsimp only at hpair
    change ((Dedicated G x y).card:ℚ)-2+CoverageSurplus (G:=G) B≤_ at hpair
    have hd := dedicated_card hc e dx dy
    have hdQ : (3:ℚ)≤(Dedicated G x y).card := by exact_mod_cast hd
    have hb := r97_exact_ordinary_budget hc hS
    have hz : (0:ℚ)≤(ActualClean G).card := by positivity
    have hN : (0:ℚ)≤(PrivateQuarticSupports G).card := by positivity
    linarith
  by_cases h0 : B.card=0
  · have hA : A={x,y} := by
      apply Subset.antisymm
      · intro v hv
        by_contra hn
        have hm : v∈B := mem_sdiff.mpr ⟨hv,hn⟩
        rw [card_eq_zero.mp h0] at hm
        simp at hm
      · intro v hv
        simp only [mem_insert,mem_singleton] at hv
        rcases hv with rfl|rfl
        · exact mem_filter.mpr ⟨mem_univ _,dx⟩
        · exact mem_filter.mpr ⟨mem_univ _,dy⟩
    exact pair_alone_impossible hc hS e dx dy hA
  obtain ⟨z,hB⟩ := card_eq_one.mp (show B.card=1 by omega)
  have hz : z∈B := by rw [hB]; simp
  obtain ⟨hzA,hzn⟩ := mem_sdiff.mp hz
  have dz := (mem_filter.mp hzA).2
  have hzx : z≠x := fun h => hzn (by simp [h])
  have hzy : z≠y := fun h => hzn (by simp [h])
  exact pair_plus_isolate_impossible hc hS e dx dy dz hzx hzy (mem_filter.mp (hBiso hz)).2 hB

end Main7A2.Lean2R158
#print axioms Main7A2.Lean2R158.pair_plus_isolate_impossible
#print axioms Main7A2.Lean2R158.adjacent_five_impossible
