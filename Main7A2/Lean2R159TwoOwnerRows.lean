import Main7A2.Lean2R159TwoOwnerProfile

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem common_not_single (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y q : V} (dx : G.degree x=5) (dy : G.degree y=5) (hxy : x≠y)
    (hx : q∈fullNeighbours G x) (hy : q∈fullNeighbours G y) :
    q∉ActualFiveReceivers G∪MixedOwned G := by
  intro h
  have hcard := ((single_owner_support_iff hc hS q).1 h).2
  have hsub : ({x,y}:Finset V)⊆(FiveVertices G).filter (G.Adj q) := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with hv|hv
    · subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dx⟩,((mem_fullNeighbours G x q).1 hx).1.symm⟩
    · subst v
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dy⟩,((mem_fullNeighbours G y q).1 hy).1.symm⟩
  have hle := card_le_card hsub
  rw [card_pair hxy,hcard] at hle
  omega

theorem owner_row_count (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) :
    (fullNeighbours G x).card=(PNeighbours G x).card+
      (fullNeighbours G x∩MixedOwned G).card+(fullNeighbours G x∩fullNeighbours G y).card := by
  classical
  let F := fullNeighbours G x
  let H := fullNeighbours G y
  let P := PNeighbours G x
  let M := F∩MixedOwned G
  let C := F∩H
  have hp : P⊆F := r106_private_subset x
  have hPM : Disjoint P M := disjoint_left.mpr (fun q hqP hqM =>
    disjoint_left.mp (private_mixed_disjoint hc hS) (mem_filter.mp hqP).1 (mem_inter.mp hqM).2)
  have hC : Disjoint (P∪M) C := by
    apply disjoint_left.mpr
    intro q hq hqC
    obtain ⟨hx,hy⟩ := mem_inter.mp hqC
    apply common_not_single hc hS dx dy hxy hx hy
    rcases mem_union.mp hq with h|h
    · exact mem_union_left _ (mem_filter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).2
  have he : P∪M∪C=F := by
    apply Subset.antisymm (union_subset (union_subset hp inter_subset_left) inter_subset_left)
    intro q hq
    by_cases h : q∈H
    · exact mem_union_right _ (mem_inter.mpr ⟨hq,h⟩)
    · rcases mem_union.mp (owner_single_support hc hS hA dx hq h) with hP|hM
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hP,((mem_fullNeighbours G x q).1 hq).1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hq,hM⟩))
  have hh := congrArg Finset.card he
  rw [card_union_of_disjoint hC,card_union_of_disjoint hPM] at hh
  exact hh.symm

theorem mixed_partition (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) :
    MixedOwned G=(fullNeighbours G x∩MixedOwned G)∪(fullNeighbours G y∩MixedOwned G) ∧
    Disjoint (fullNeighbours G x∩MixedOwned G) (fullNeighbours G y∩MixedOwned G) := by
  classical
  constructor
  · apply Subset.antisymm _ (union_subset inter_subset_right inter_subset_right)
    intro q hq
    obtain ⟨v,dv,hv⟩ := Main7A2.Lean2R158.mixed_has_owner hq
    have hm : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
    rw [hA,mem_insert,mem_singleton] at hm
    rcases hm with hm|hm
    · subst v
      exact mem_union_left _ (mem_inter.mpr ⟨hv,hq⟩)
    · subst v
      exact mem_union_right _ (mem_inter.mpr ⟨hv,hq⟩)
  · apply disjoint_left.mpr
    intro q hqx hqy
    exact common_not_single hc hS dx dy hxy (mem_inter.mp hqx).1 (mem_inter.mp hqy).1
      (mem_union_right _ (mem_inter.mp hqx).2)

theorem row_credit_half_eq_mixed (hc : SevenCritical G) (hS : defectSum G≤2)
    {x : V} (dx : G.degree x=5) :
    (fullNeighbours G x).filter (fun q => FiveCredit G q=1/2)=fullNeighbours G x∩MixedOwned G := by
  ext q
  constructor
  · intro h
    obtain ⟨hF,hc'⟩ := mem_filter.mp h
    rcases mem_union.mp (Main7A2.Lean2R158.full_neighbour_owned dx hF) with hp|hm
    · have hpos := (mem_filter.mp hp).2
      have hzero := (mem_filter.mp (mem_filter.mp hp).1).2
      have hs := lowHits_split (G:=G) q
      have he : ((lowHits G q).card:ℚ)=(neighboursIn G (FiveVertices G) q:ℚ) := by
        exact_mod_cast (show ((lowHits G q).card:ℤ)=neighboursIn G (FiveVertices G) q by omega)
      unfold FiveCredit at hc'
      rw [he,div_self (by exact_mod_cast (ne_of_gt hpos))] at hc'
      norm_num at hc'
    · exact mem_inter.mpr ⟨hF,hm⟩
  · intro h
    obtain ⟨hF,hm⟩ := mem_inter.mp h
    obtain ⟨h2,h1,_,_⟩ := r97_mixed_exact hc hS hm
    exact mem_filter.mpr ⟨hF,by norm_num [FiveCredit,h2,h1]⟩

theorem isolate_of_two {x y : V} (hA : FiveVertices G={x,y}) (hind : ¬ G.Adj x y) :
    ∀ v, G.Adj x v → G.degree v≠5 := by
  intro v e dv
  have hv : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
  rw [hA,mem_insert,mem_singleton] at hv
  rcases hv with h|h
  · exact e.ne h.symm
  · exact hind (h ▸ e)

theorem one_two_full_forces_both (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hind : ¬ G.Adj x y) (hF2 : (fullNeighbours G x).card=2)
    (hyformula : (fullNeighbours G y).card+(PNeighbours G y).card=4) :
    (fullNeighbours G y).card=2 := by
  classical
  have hpa := five_two_full_two_receivers hc dx hF2
    (fun v e dv => r44c_no_tight45 G hc hS dv dx e.symm)
  have hP := eq_of_subset_of_card_le (r106_private_subset (G:=G) x) (by omega)
  have hC : fullNeighbours G y∩fullNeighbours G x=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hy,hx⟩ := mem_inter.mp hq
    have hp : q∈PNeighbours G x := hP.symm ▸ hx
    exact common_not_single hc hS dx dy hxy hx hy (mem_union_left _ (mem_filter.mp hp).1)
  have hrow := owner_row_count hc hS (by rwa [pair_comm]) dy dx hxy.symm
  rw [hC,card_empty,add_zero] at hrow
  have hformula := singleton_credit_formula hc hS dy
  rw [row_credit_half_eq_mixed hc hS dy] at hformula
  have hq : ((fullNeighbours G y).card:ℚ)=((PNeighbours G y).card:ℚ)+
      ((fullNeighbours G y∩MixedOwned G).card:ℚ) := by exact_mod_cast hrow
  have hq' : ((fullNeighbours G y).card:ℚ)+((PNeighbours G y).card:ℚ)=4 := by exact_mod_cast hyformula
  have he : CoverageSurplus (G:=G) {y}=1 := by linarith
  exact (singleton_coverage_margin_rigidity hc hS dy
    (isolate_of_two (by rwa [pair_comm]) (fun e => hind e.symm))).2 he |>.2.1

theorem two_private_many_impossible (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hind : ¬ G.Adj x y) (hp : 2≤(ActualFiveReceivers G).card) : False := by
  classical
  obtain ⟨hx1,hy1,hz,hn,hFx,hFy⟩ := two_owner_profile hc hS hA dx dy hxy hind
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair hxy]
  let F := fullNeighbours G x
  let H := fullNeighbours G y
  let Px := PNeighbours G x
  let Py := PNeighbours G y
  let Mx := F∩MixedOwned G
  let My := H∩MixedOwned G
  let C := F∩H
  have hFmin := five_full_count_ge_two_R41 hc dx
  have hHmin := five_full_count_ge_two_R41 hc dy
  change F.card+Px.card=4 at hFx
  change H.card+Py.card=4 at hFy
  change 2≤F.card at hFmin
  change 2≤H.card at hHmin
  obtain ⟨hPe,hPd⟩ := owner_private_partition hA hxy
  have hpc : (ActualFiveReceivers G).card=Px.card+Py.card := by rw [hPe,card_union_of_disjoint hPd]
  have ht : (MixedOwned G).card=Mx.card+My.card := by
    obtain ⟨he,hd⟩ := mixed_partition hc hS hA dx dy hxy
    rw [he,card_union_of_disjoint hd]
  have hrx := owner_row_count hc hS hA dx dy hxy
  have hry := owner_row_count hc hS (by rwa [pair_comm]) dy dx hxy.symm
  rw [inter_comm (fullNeighbours G y) (fullNeighbours G x)] at hry
  change F.card=Px.card+Mx.card+C.card at hrx
  change H.card=Py.card+My.card+C.card at hry
  have finish (hf : F.card=2) (hh : H.card=2) : False := by
    have hM0 : (MixedOwned G).card=0 := by omega
    have h4 := Main7A2.Lean2R158.no_quartic_of_small_boundary hc hS (by simp [hn,hM0])
    by_cases hg : (degreeClass G 3).card=0
    · exact Main7A2.Lean2R158.no_low_terminal hc hS h4 hg
    · apply r80_double_three_six_closed hc hS h4 ha _ (by omega)
      intro v hv
      rw [hA,mem_insert,mem_singleton] at hv
      rcases hv with hv|hv
      · subst v; exact hf
      · subst v; exact hh
  by_cases hf : F.card=2
  · exact finish hf (one_two_full_forces_both hc hS hA dx dy hxy hind hf hFy)
  by_cases hh : H.card=2
  · exact finish (one_two_full_forces_both hc hS (by rwa [pair_comm]) dy dx hxy.symm
      (fun e => hind e.symm) hh hFx) hh
  have hF3 : F.card=3 := by omega
  have hH3 : H.card=3 := by omega
  have hMx : Mx.card≤1 := three_owner_mixed_row_le_one hc hS dx (isolate_of_two hA hind) hF3
  have hMy : My.card≤1 := three_owner_mixed_row_le_one hc hS dy
    (isolate_of_two (by rwa [pair_comm]) (fun e => hind e.symm)) hH3
  have hpart := r68_five_six_full_partition hc dx
    (fun v e dv => r44c_no_tight45 G hc hS dv dx e.symm) (isolate_of_two hA hind)
  change F.card+(ThreeOwnerSixRow G x).card=5 at hpart
  have hC1 : C.card≤1 := three_owner_pair_strong_cap hc hS dx dy hxy hind (.inl (by omega))
  have hbd := (r97_quartic_boundary_even hc hS).2.2
  rw [hn,card_empty,zero_add] at hbd
  exact hbd (by omega)

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.two_private_many_impossible
