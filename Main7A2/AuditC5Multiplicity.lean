import Main7A2.AuditFiveCapacityPhysical
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem C5_clean_ge_cubic_multiplicity (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hyC : y ∈ clmzC G) (hs : G.degree s = 5) (eys : G.Adj y s) :
    ((G.neighborFinset x).filter (fun w => w ∈ clmzC G)).card + 1 ≤
      ((ActualClean G).filter (G.Adj y)).card := by
  classical
  have hy := ((mem_clmzC G y).1 hyC).1
  have hsx : s ≠ x := by intro e; rw [e,hx] at hs; omega
  let N := ((G.neighborFinset y).erase x).erase s
  have hxN := (G.mem_neighborFinset y x).2 hxy.symm
  have hsN : s ∈ (G.neighborFinset y).erase x :=
    mem_erase.mpr ⟨hsx,(G.mem_neighborFinset y s).2 eys⟩
  have hN : N.card = 5 := by
    dsimp [N]
    rw [card_erase_of_mem hsN,card_erase_of_mem hxN,
      SimpleGraph.card_neighborFinset_eq_degree,hy]
  have data (w : V) (hw : w ∈ N) : w ≠ s ∧ w ≠ x ∧ G.Adj y w := by
    obtain ⟨hws,hw'⟩ := mem_erase.mp hw
    obtain ⟨hwx,hw''⟩ := mem_erase.mp hw'
    exact ⟨hws,hwx,(G.mem_neighborFinset y w).1 hw''⟩
  let F := (G.neighborFinset y).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have hF : 5 ≤ F.card := by
    have h := hc.vizing_adjacency hxy.symm
    change 8 ≤ G.degree x + F.card at h
    omega
  have hsub : F ⊆ N := by
    intro w hw
    obtain ⟨hwN,hw7,hwx⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨fun e => by rw [e,hs] at hw7; omega,
      mem_erase.mpr ⟨hwx,hwN⟩⟩
  have hFN : F = N := eq_of_subset_of_card_le hsub (by omega)
  have full (w : V) (hw : w ∈ N) : G.degree w = 7 :=
    (mem_filter.mp (show w ∈ F from hFN.symm ▸ hw)).2.1
  let T := (G.neighborFinset x).filter (fun w => w ∈ clmzC G)
  let A := (G.neighborFinset x).filter (fun w => w ∉ clmzC G)
  have hTA := card_filter_add_card_filter_not (s := G.neighborFinset x)
    (fun w => w ∈ clmzC G)
  change T.card + A.card = (G.neighborFinset x).card at hTA
  rw [SimpleGraph.card_neighborFinset_eq_degree,hx] at hTA
  let R := N.filter (fun w => ∃ z ∈ lowHits G w, z ≠ x)
  have hR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw u hu
    obtain ⟨hwN,z,hz,hzx⟩ := mem_filter.mp hw
    obtain ⟨huN,t,ht,htx⟩ := mem_filter.mp hu
    obtain ⟨hws,hwx,eyw⟩ := data w hwN
    obtain ⟨hus,hux,eyu⟩ := data u huN
    obtain ⟨ewz,hzle⟩ := (mem_lowHits G w z).1 hz
    obtain ⟨eut,htle⟩ := (mem_lowHits G u t).1 ht
    have hzy : z ≠ y := by intro e; rw [e,hy] at hzle; omega
    have hty : t ≠ y := by intro e; rw [e,hy] at htle; omega
    exact C5_remote_support_unique hc hxy hx hy hs hsx hzle hwx.symm
      hzx.symm hzy.symm htle hux.symm htx.symm hty.symm hws hus
      eys eyw ewz.symm eyu eut.symm
  let D := N.filter (fun w => w ∉ ActualClean G)
  let K := N.filter (fun w => w ∈ ActualClean G)
  have hDsub : D ⊆ A ∪ R := by
    intro w hw
    obtain ⟨hwN,hwZ⟩ := mem_filter.mp hw
    by_cases hr : w ∈ R
    · exact mem_union_right _ hr
    · have hw7 := full w hwN
      have hn : (lowHits G w).card ≠ 0 := by
        intro h
        exact hwZ (mem_filter.mpr ⟨mem_univ _,hw7,h⟩)
      obtain ⟨z,hz⟩ := card_ne_zero.mp hn
      have allx (v : V) (hv : v ∈ lowHits G w) : v = x := by
        by_contra h
        exact hr (mem_filter.mpr ⟨hwN,v,hv,h⟩)
      have hzx := allx z hz
      subst z
      have ewx := ((mem_lowHits G w x).1 hz).1
      have hnC : w ∉ clmzC G := by
        intro h
        obtain ⟨_,a,b,hab,ewa,ha,ewb,hb⟩ := (mem_clmzC G w).1 h
        have ea := allx a ((mem_lowHits G w a).2 ⟨ewa,by omega⟩)
        have eb := allx b ((mem_lowHits G w b).2 ⟨ewb,hb⟩)
        exact hab (ea.trans eb.symm)
      exact mem_union_left _ (mem_filter.mpr ⟨(G.mem_neighborFinset x w).2 ewx.symm,hnC⟩)
  have hD := card_le_card hDsub
  have hAR := card_union_le A R
  have hpart := card_filter_add_card_filter_not (s := N) (fun w => w ∈ ActualClean G)
  change K.card + D.card = N.card at hpart
  have hKsub : K ⊆ (ActualClean G).filter (G.Adj y) := by
    intro w hw
    obtain ⟨hwN,hwZ⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hwZ,(data w hwN).2.2⟩
  have hK := card_le_card hKsub
  change T.card + 1 ≤ ((ActualClean G).filter (G.Adj y)).card
  omega

theorem C5_cubic_multiplicity_le_one_of_two_clean (hc : SevenCritical G)
    (h5 : AllC5 G) (hz : (ActualClean G).card = 2)
    {x : V} (hx : G.degree x = 3) :
    ((G.neighborFinset x).filter (fun w => w ∈ clmzC G)).card ≤ 1 := by
  classical
  let T := (G.neighborFinset x).filter (fun w => w ∈ clmzC G)
  by_contra hn
  have hp : 0 < T.card := by change ¬ T.card ≤ 1 at hn; omega
  obtain ⟨y,hy⟩ := card_pos.mp hp
  obtain ⟨hxy',hyC⟩ := mem_filter.mp hy
  have hxy := (G.mem_neighborFinset x y).1 hxy'
  obtain ⟨u,s,hu,hs,e,f⟩ := h5 y hyC
  have hy7 := ((mem_clmzC G y).1 hyC).1
  have hsu : s ≠ u := by intro h; rw [h,hu] at hs; omega
  have hpair := special_lowHits_pair hc e hu hy7 (by omega) hsu f
  have hm := (mem_lowHits G y x).2 ⟨hxy.symm,by omega⟩
  rw [hpair] at hm
  simp only [mem_insert,mem_singleton] at hm
  have hxu : x = u := hm.resolve_right (fun h => by rw [h,hs] at hx; omega)
  subst u
  have h := C5_clean_ge_cubic_multiplicity hc hxy hx hyC hs f
  have hcap := card_filter_le (ActualClean G) (G.Adj y)
  change T.card + 1 ≤ ((ActualClean G).filter (G.Adj y)).card at h
  change ¬ T.card ≤ 1 at hn
  omega
end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.C5_clean_ge_cubic_multiplicity
#print axioms Main7A2.AuditSpecial.C5_cubic_multiplicity_le_one_of_two_clean
