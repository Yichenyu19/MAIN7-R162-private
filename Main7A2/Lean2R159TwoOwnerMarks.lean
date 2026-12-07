import Main7A2.Lean2R159TwoOwnerRows

open Main7 Finset Main7A2 Main7A2.AuditParity Main7A2.AuditSpecial
open Main7A2.AuditSpecial.MarkedBudget Main7A2.Lean1R143
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 8000000
namespace Main7A2.Lean2R159
universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem six_row_eq (v : V) :
    neighboursIn G (degreeClass G 6) v = ((ThreeOwnerSixRow G v).card:ℤ) := by
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 6).filter (G.Adj v) = ThreeOwnerSixRow G v := by
    ext s
    simp only [ThreeOwnerSixRow,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
    tauto
  rw [he]

theorem two_mark_union {x y : V} (hA : FiveVertices G={x,y}) :
    MarkedSix G=ThreeOwnerSixRow G x∪ThreeOwnerSixRow G y := by
  classical
  ext s
  simp only [MarkedSix,ThreeOwnerSixRow,mem_filter,mem_degreeClass,mem_union,SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨ds,v,dv,es⟩
    have hv : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv⟩
    rw [hA,mem_insert,mem_singleton] at hv
    rcases hv with hv|hv
    · subst v; exact .inl ⟨es.symm,ds⟩
    · subst v; exact .inr ⟨es.symm,ds⟩
  · intro hs
    have hx : x∈FiveVertices G := by rw [hA]; simp
    have hy : y∈FiveVertices G := by rw [hA]; simp
    rcases hs with h|h
    · exact ⟨h.2,x,(mem_filter.mp hx).2,h.1.symm⟩
    · exact ⟨h.2,y,(mem_filter.mp hy).2,h.1.symm⟩

theorem pair_five_row (hA : FiveVertices G={x,y}) (hxy : x≠y) (s : V) :
    neighboursIn G (FiveVertices G) s=(if G.Adj s x then 1 else 0)+(if G.Adj s y then 1 else 0) := by
  unfold neighboursIn
  rw [hA,sum_pair hxy]

theorem no_shared_mark (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hz : ActualClean G=∅) (hp : (ActualFiveReceivers G).card≤1) :
    Disjoint (ThreeOwnerSixRow G x) (ThreeOwnerSixRow G y) := by
  classical
  apply disjoint_left.mpr
  intro s hsx hsy
  have ds := (mem_filter.mp hsx).2
  have ex := ((G.mem_neighborFinset x s).1 (mem_filter.mp hsx).1).symm
  have ey := ((G.mem_neighborFinset y s).1 (mem_filter.mp hsy).1).symm
  have hrow := pair_five_row hA hxy s
  rw [if_pos ex,if_pos ey] at hrow
  have hh := shared_mark_actual_budget hc hS ds dx dy hxy ex ey (by omega)
  have ha : (FiveVertices G).card=2 := by rw [hA,card_pair hxy]
  rw [ha] at hh
  norm_num at hh
  have hp' := r77_nin_le_card (G:=G) (ActualFiveReceivers G) s
  have hz' : neighboursIn G (ActualClean G) s=0 := by rw [hz,r35c_neighboursIn_card]; simp
  have hnon : 0≤neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  omega

theorem marked_incidence_two (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hind : ¬ G.Adj x y) (hz : ActualClean G=∅)
    (hp : (ActualFiveReceivers G).card≤1)
    (hFx : (fullNeighbours G x).card+(PNeighbours G x).card=4)
    (hFy : (fullNeighbours G y).card+(PNeighbours G y).card=4) :
    edgesBetween G (FiveVertices G) (degreeClass G 6) = (ActualFiveReceivers G).card+2 ∧
    (MarkedSix G).card=(ActualFiveReceivers G).card+2 := by
  classical
  have hpartx := r68_five_six_full_partition hc dx
    (fun v e d => r44c_no_tight45 G hc hS d dx e.symm) (isolate_of_two hA hind)
  have hparty := r68_five_six_full_partition hc dy
    (fun v e d => r44c_no_tight45 G hc hS d dy e.symm)
    (isolate_of_two (by rwa [pair_comm]) (fun e => hind e.symm))
  change (fullNeighbours G x).card+(ThreeOwnerSixRow G x).card=5 at hpartx
  change (fullNeighbours G y).card+(ThreeOwnerSixRow G y).card=5 at hparty
  obtain ⟨hpe,hpd⟩ := owner_private_partition hA hxy
  have hP : (ActualFiveReceivers G).card=(PNeighbours G x).card+(PNeighbours G y).card := by
    rw [hpe,card_union_of_disjoint hpd]
  have hJ : edgesBetween G (FiveVertices G) (degreeClass G 6)=
      ((ThreeOwnerSixRow G x).card:ℤ)+(ThreeOwnerSixRow G y).card := by
    unfold edgesBetween
    rw [hA,sum_pair hxy,six_row_eq,six_row_eq]
  have hM : (MarkedSix G).card=(ThreeOwnerSixRow G x).card+(ThreeOwnerSixRow G y).card := by
    rw [two_mark_union hA,card_union_of_disjoint (no_shared_mark hc hS hA dx dy hxy hz hp)]
  exact ⟨by omega,by omega⟩

theorem pure_not_other_private {x y q : V}
    (hA : FiveVertices G={x,y}) (dx : G.degree x=5)
    (hz : ActualClean G=∅) (hq : q∈PureFull G) (hny : ¬ G.Adj q y) :
    q∈PNeighbours G x := by
  classical
  obtain ⟨hq7,hL⟩ := mem_filter.mp hq
  have dq := (mem_degreeClass G q 7).1 hq7
  have hsub : lowHits G q⊆{x} := by
    intro v hv
    obtain ⟨ev,dv⟩ := (mem_lowHits G q v).1 hv
    have dv5 : G.degree v=5 := by
      by_contra hn
      have hm : v∈(Low G).filter (G.Adj q) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega⟩,ev⟩
      have hp := card_pos.mpr ⟨v,hm⟩
      rw [r35c_neighboursIn_card] at hL
      omega
    have hvA : v∈FiveVertices G := mem_filter.mpr ⟨mem_univ _,dv5⟩
    rw [hA,mem_insert,mem_singleton] at hvA
    rcases hvA with hvA|hvA
    · exact mem_singleton.mpr hvA
    · exact False.elim (hny (hvA ▸ ev))
  have hn : (lowHits G q).Nonempty := by
    by_contra h
    have hqZ : q∈ActualClean G := mem_filter.mpr ⟨mem_univ _,dq,by
      rw [not_nonempty_iff_eq_empty.mp h,card_empty]⟩
    rw [hz] at hqZ
    exact notMem_empty q hqZ
  obtain ⟨v,hv⟩ := hn
  have hvx := mem_singleton.mp (hsub hv)
  have he : lowHits G q={x} := Subset.antisymm hsub (fun u hu => by
    have hux := mem_singleton.mp hu
    rwa [hux,← hvx])
  have hxL : x∈lowHits G q := by rw [he]; simp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,dq,x,dx,he⟩,((mem_lowHits G q x).1 hxL).1.symm⟩

theorem cross_double_bound (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y s : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hz : ActualClean G=∅) (ds : G.degree s=6)
    (ex : G.Adj s x) (ey : ¬ G.Adj s y) :
    ((CrossTargets G s x).card:ℤ)+neighboursIn G (DoubleFull G) s≤(PNeighbours G x).card := by
  classical
  let R := (PureFull G).filter (G.Adj s)
  let C := R.filter (G.Adj y)
  have hsub : R\C⊆PNeighbours G x := by
    intro q hq
    obtain ⟨hR,hn⟩ := mem_sdiff.mp hq
    exact pure_not_other_private hA dx hz (mem_filter.mp hR).1
      (fun e => hn (mem_filter.mpr ⟨hR,e.symm⟩))
  have hcap := card_le_card hsub
  have hd := card_sdiff_add_card_eq_card (show C⊆R from filter_subset _ _)
  change (R\C).card+C.card=R.card at hd
  have hys : y≠s := by intro h; rw [h,ds] at dy; omega
  have hcross := cross_common_row hc hS ex ds dx hys hxy.symm dy
  rw [if_neg ey] at hcross
  change ((CrossTargets G s x).card:ℤ)+(C.card:ℤ)+0≤Slack G s+1 at hcross
  have hrow := pair_five_row hA hxy s
  rw [if_pos ex,if_neg ey] at hrow
  unfold Slack at hcross
  rw [r35c_neighboursIn_card G (PureFull G) s,hrow] at hcross
  change ((CrossTargets G s x).card:ℤ)+(C.card:ℤ)+0≤(R.card:ℤ)-(1+0)-
    neighboursIn G (Low G) s-neighboursIn G (DoubleFull G) s+1 at hcross
  have hnon : 0≤neighboursIn G (Low G) s := by rw [r35c_neighboursIn_card]; positivity
  omega

theorem cross_free_if_private_zero (hc : SevenCritical G) (hS : defectSum G≤2)
    {x y : V} (hA : FiveVertices G={x,y}) (dx : G.degree x=5) (dy : G.degree y=5)
    (hxy : x≠y) (hz : ActualClean G=∅) (hp : (PNeighbours G x).card=0)
    (hd : Disjoint (ThreeOwnerSixRow G x) (ThreeOwnerSixRow G y)) :
    ∀ s∈ThreeOwnerSixRow G x,
      neighboursIn G (DoubleFull G) s=0 ∧ ∀ t∈ThreeOwnerSixRow G y, ¬ G.Adj s t := by
  intro s hs
  have ds := (mem_filter.mp hs).2
  have ex := ((G.mem_neighborFinset x s).1 (mem_filter.mp hs).1).symm
  have ey : ¬ G.Adj s y := fun e => disjoint_left.mp hd hs
    (mem_filter.mpr ⟨(G.mem_neighborFinset y s).2 e.symm,ds⟩)
  have h := cross_double_bound hc hS hA dx dy hxy hz ds ex ey
  have hnon : 0≤neighboursIn G (DoubleFull G) s := by rw [r35c_neighboursIn_card]; positivity
  have hzero : (CrossTargets G s x).card=0 := by omega
  refine ⟨by omega,?_⟩
  intro t ht est
  have dt := (mem_filter.mp ht).2
  have ety := ((G.mem_neighborFinset y t).1 (mem_filter.mp ht).1).symm
  have htM : t∈MarkedSix G := mem_filter.mpr ⟨(mem_degreeClass G t 6).2 dt,y,dy,ety⟩
  have htC : t∈CrossTargets G s x := mem_filter.mpr ⟨htM,est,y,dy,hxy.symm,ety⟩
  have hpC := card_pos.mpr ⟨t,htC⟩
  omega

end Main7A2.Lean2R159
#print axioms Main7A2.Lean2R159.marked_incidence_two
#print axioms Main7A2.Lean2R159.cross_free_if_private_zero
