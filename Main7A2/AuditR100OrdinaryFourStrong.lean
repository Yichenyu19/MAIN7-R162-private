import Main7A2.AuditR100OrdinaryFiveMatching
open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace FourStrongRoot
variable {x y : V} (R : FourStrongRoot G x y)
include R

theorem strong_end_quartic (hc : SevenCritical G)
    {w z : V} (ew : G.Adj y w) (hwx : w ≠ x)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (e : G.Adj w z) : G.degree z = 4 := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  let g : (FanRoot G x y).Adj w z := fanRoot_adj_of_ne e hwx ew.ne.symm
  have hcR := R.arm_common hc φ w ew hwx z hzx hzy hz g
  obtain ⟨v,t,hvw,ev,hvx,htx,hty,ht,l,hl⟩ := R.other_arm_of_common hc φ hcR w
  exact (R.same_colour_quartics hc φ ew ev hwx hvx hvw.symm hzx hzy htx hty hz ht g l hl.symm).1

theorem four_quartics (hc : SevenCritical G) : 4 ≤ (degreeClass G 4).card := by
  classical
  let A := (G.neighborFinset y).erase x
  have ha : A.card = 4 := by
    dsimp [A]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 R.edge.symm),SimpleGraph.card_neighborFinset_eq_degree,R.dy]
  have hdata (w : V) (hw : w ∈ A) : ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4 :=
    (R.arms w ((G.mem_neighborFinset y w).1 (mem_erase.mp hw).2) (mem_erase.mp hw).1).2
  let f (w : V) : V := if h : w ∈ A then Classical.choose (hdata w h) else y
  have hp (w : V) (hw : w ∈ A) :
      f w ≠ x ∧ f w ≠ y ∧ G.Adj w (f w) ∧ G.degree (f w) ≤ 4 := by
    have hf : f w = Classical.choose (hdata w hw) := by simp [f,hw]
    obtain ⟨h1,h2,h3,h4⟩ := Classical.choose_spec (hdata w hw)
    exact ⟨fun h => h1 (hf.symm.trans h),fun h => h2 (hf.symm.trans h),hf.symm ▸ h3,
      (congrArg (fun v : V => G.degree v) hf).trans_le h4⟩
  have hsub : A.image f ⊆ degreeClass G 4 := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hzx,hzy,e,hz4⟩ := hp w hw
    exact (mem_degreeClass G (f w) 4).2 (R.strong_end_quartic hc
      ((G.mem_neighborFinset y w).1 (mem_erase.mp hw).2) (mem_erase.mp hw).1 hzx hzy hz4 e)
  have hinj : Set.InjOn f (↑A : Set V) := by
    intro w hw v hv he
    by_contra hn
    have hw' : w ∈ A := hw
    have hv' : v ∈ A := hv
    obtain ⟨hzx,hzy,e,hz4⟩ := hp w hw'
    have e' := (hp v hv').2.2.1
    rw [← he] at e'
    exact R.graph_distinct_ends hc ((G.mem_neighborFinset y w).1 (mem_erase.mp hw').2)
      ((G.mem_neighborFinset y v).1 (mem_erase.mp hv').2)
      (mem_erase.mp hw').1 (mem_erase.mp hv').1 hn hzx hzy hz4 e e'
  have h := card_le_card hsub
  rw [card_image_of_injOn hinj,ha] at h
  exact h

theorem full_four (hc : SevenCritical G) : (fullNeighbours G y).card = 4 := by
  classical
  have he : fullNeighbours G y = (G.neighborFinset y).erase x := by
    ext w
    constructor
    · intro hw
      obtain ⟨e,hw7⟩ := (mem_fullNeighbours G y w).1 hw
      exact mem_erase.mpr ⟨fun h => by rw [h,R.dx] at hw7; omega,(G.mem_neighborFinset y w).2 e⟩
    · intro hw
      obtain ⟨hn,hN⟩ := mem_erase.mp hw
      have e := (G.mem_neighborFinset y w).1 hN
      exact (mem_fullNeighbours G y w).2 ⟨e,(R.arms w e hn).1⟩
  rw [he,card_erase_of_mem ((G.mem_neighborFinset y x).2 R.edge.symm),SimpleGraph.card_neighborFinset_eq_degree,R.dy]

end FourStrongRoot
namespace MarkedBudget
theorem r100_ordinary_four_strong_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x y : V} (R : FourStrongRoot G x y) : False := by
  classical
  let A := FiveVertices G
  let F := fullNeighbours G y
  have hyA : y ∈ A := mem_filter.mpr ⟨mem_univ _,R.dy⟩
  have hF : F.card = 4 := R.full_four hc
  have hk := R.four_quartics hc
  have hn5 : ∀ v, G.Adj y v → G.degree v ≠ 5 := by
    intro v e hd
    by_cases h : v = x
    · rw [h,R.dx] at hd
      omega
    · have hh := (R.arms v e h).1
      omega
  have hdata (w : V) (hw : w ∈ F) :
      (lowHits G w).card = 2 ∧ w ∈ MixedOwned G := by
    obtain ⟨e,hw7⟩ := (mem_fullNeighbours G y w).1 hw
    have hwx : w ≠ x := fun h => by rw [h,R.dx] at hw7; omega
    obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms w e hwx
    have hz4 := R.strong_end_quartic hc e hwx hzx hzy hz ez
    have hmz := (mem_lowHits G w z).2 ⟨ez,by omega⟩
    have hmy := (mem_lowHits G w y).2 ⟨e.symm,by rw [R.dy]⟩
    have hpair : ({z,y}:Finset V) ⊆ lowHits G w := by
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hmz
      · exact hmy
    have hlo := card_le_card hpair
    rw [card_pair hzy] at hlo
    have hu := r95_quartic_Q3_closed hc hS hz4 ((mem_fullNeighbours G z w).2 ⟨ez.symm,hw7⟩)
    have hN := r35c_neighboursIn_card (G := G) (FiveVertices G) w
    have hN' := r35c_neighboursIn_card (G := G) (Low G) w
    have hY : y ∈ (FiveVertices G).filter (G.Adj w) := mem_filter.mpr ⟨hyA,e.symm⟩
    have hZ : z ∈ (Low G).filter (G.Adj w) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hz⟩,ez⟩
    have hYp := card_pos.mpr (show ((FiveVertices G).filter (G.Adj w)).Nonempty from ⟨y,hY⟩)
    have hZp := card_pos.mpr (show ((Low G).filter (G.Adj w)).Nonempty from ⟨z,hZ⟩)
    refine ⟨by omega,mem_filter.mpr ⟨(mem_degreeClass G w 7).2 hw7,by omega,by omega⟩⟩
  have hGood : GoodFiveSlots G y = F := by
    ext w
    constructor
    · exact fun hw => (mem_filter.mp hw).1
    · intro hw
      exact mem_filter.mpr ⟨hw,by rw [(hdata w hw).1],by simp [r67_C_empty_low_excess hc hS]⟩
  have hMid : MidFiveSlots G y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := (mem_filter.mp hw).2.1
    have h' := (hdata w (mem_filter.mp hw).1).1
    omega
  have hP : PNeighbours G y = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwP,e⟩ := mem_filter.mp hw
    obtain ⟨_,hw7,z,hz,hL⟩ := mem_filter.mp hwP
    have hwF : w ∈ F := (mem_fullNeighbours G y w).2 ⟨e,hw7⟩
    have hh := (hdata w hwF).1
    rw [hL,card_singleton] at hh
    omega
  have hcharge := r43c_ordinary_five_identity hc hS R.dy
    (fun v e hd => r44c_no_tight45 G hc hS hd R.dy e.symm)
  rw [hGood,hMid,hP,hF] at hcharge
  norm_num at hcharge
  have hμ : clmzCharge G y = 1 := by linarith
  have hσ := r99_sigma_ge_one hc hS
  have hb := r97_exact_ordinary_budget hc hS
  have hm := r97_exact_marked_budget hc hS
  have hB : (0:ℚ) ≤ (Budget G:ℚ) := by exact_mod_cast r95_budget_nonneg hc
  have hcap := r100_five_internal_cap hc hS R.dy hn5
  have hcapQ : (edgesBetween G A A:ℚ) ≤ (A.card:ℚ)-1 := by exact_mod_cast hcap
  have hNnon : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  have hznon : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hbound := (r97_quartic_boundary_even hc hS).2.1
  have hboundQ : (8:ℚ) ≤ (PrivateQuarticSupports G).card + (MixedOwned G).card := by
    exact_mod_cast (show 8 ≤ (PrivateQuarticSupports G).card + (MixedOwned G).card by omega)
  by_cases hA : A.card = 1
  · have he : A = {y} := by
      apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr hyA) _).symm
      rw [hA,card_singleton]
    have hmixed : MixedOwned G ⊆ F := by
      intro w hw
      obtain ⟨hw7,hpos,_⟩ := mem_filter.mp hw
      rw [r35c_neighboursIn_card] at hpos
      change 0 < ((A.filter (G.Adj w)).card:ℤ) at hpos
      rw [he] at hpos
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (({y}:Finset V).filter (G.Adj w)).card by omega)
      have hzY := mem_singleton.mp (mem_filter.mp hz).1
      exact (mem_fullNeighbours G y w).2 ⟨hzY ▸ (mem_filter.mp hz).2.symm,(mem_degreeClass G w 7).1 hw7⟩
    have hB4 := card_le_card hmixed
    have hBq : ((MixedOwned G).card:ℚ) ≤ 4 := by exact_mod_cast (show (MixedOwned G).card ≤ 4 by omega)
    linarith
  · obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y}:Finset V).card < A.card by simp; have := card_pos.mpr (show A.Nonempty from ⟨y,hyA⟩); omega)
    have hvy : v ≠ y := fun h => hvn (by simp [h])
    have hp := r94_five_quarter hc hS (mem_filter.mp hv).2
    have hs := sum_le_sum_of_subset_of_nonneg (f := clmzCharge G) (show {y,v} ⊆ A from by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption)
      (fun w _ _ => (r43c_ordinary_gateway G hc hS).2.2.2.2 w)
    rw [sum_pair hvy.symm,hμ] at hs
    have hZ : (ActualClean G).card = 0 := by
      by_contra hn
      have hh : (1:ℚ) ≤ (ActualClean G).card := by exact_mod_cast (show 1 ≤ (ActualClean G).card by omega)
      linarith
    rw [hZ] at hb hm
    norm_num at hb hm
    change (edgesBetween G A A:ℚ) ≤ (A.card:ℚ)-1 at hcapQ
    change (Budget G:ℚ) = 4*(∑ v ∈ A, clmzCharge G v) + (edgesBetween G A A:ℚ) - (A.card:ℚ) - (MixedOwned G).card at hm
    linarith

end MarkedBudget
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FourStrongRoot.strong_end_quartic
#print axioms Main7A2.AuditSpecial.FourStrongRoot.four_quartics
#print axioms Main7A2.AuditSpecial.FourStrongRoot.full_four
#print axioms Main7A2.AuditSpecial.MarkedBudget.r100_ordinary_four_strong_impossible
