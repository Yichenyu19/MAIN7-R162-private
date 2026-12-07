import Main7A2.AuditC5WeightedSlack
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In the two-clean branch the two other neighbours of the cubic
owner are genuine private cubic supports adjacent to the C centre.
No receiver or payment hypothesis is needed. -/
theorem C5_two_clean_private_stars (hc : SevenCritical G)
    {x y s : V} (hxy : G.Adj x y) (hx : G.degree x = 3)
    (hyC : y ∈ clmzC G) (hs : G.degree s = 5) (eys : G.Adj y s)
    (hz : (ActualClean G).card = 2) :
    ∀ w, G.Adj x w → w ≠ y →
      G.Adj y w ∧ G.degree w = 7 ∧ lowHits G w = {x} := by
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

  have hZcap := card_filter_le (ActualClean G) (G.Adj y)
  have hyT : y ∈ T := mem_filter.mpr ⟨(G.mem_neighborFinset x y).2 hxy,hyC⟩
  have htpos := card_pos.mpr (show T.Nonempty from ⟨y,hyT⟩)
  have hAc : A.card = 2 := by omega
  have hDc : D.card = 3 := by omega
  have hRc : R.card = 1 := by omega
  have heq : D = A ∪ R := eq_of_subset_of_card_le hDsub (by omega)
  have hdAR : Disjoint A R := by
    by_contra hn
    obtain ⟨w,hwA,hwR⟩ := not_disjoint_iff.mp hn
    have hsub : A ∪ R ⊆ A ∪ R.erase w := by
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact mem_union_left _ h
      · by_cases he : v = w
        · exact mem_union_left _ (he.symm ▸ hwA)
        · exact mem_union_right _ (mem_erase.mpr ⟨he,h⟩)
    have h := card_le_card hsub
    have h' := card_union_le A (R.erase w)
    have h'' := card_erase_add_one hwR
    have hD' : (A ∪ R).card = 3 := by rw [← heq,hDc]
    omega
  have hT1 : T.card ≤ 1 := by omega
  intro w exw hwy
  have hnC : w ∉ clmzC G := by
    intro hwC
    have hwT : w ∈ T := mem_filter.mpr ⟨(G.mem_neighborFinset x w).2 exw,hwC⟩
    exact hwy (card_le_one.mp hT1 w hwT y hyT)
  have hwA : w ∈ A := mem_filter.mpr ⟨(G.mem_neighborFinset x w).2 exw,hnC⟩
  have hwD : w ∈ D := heq.symm ▸ mem_union_left R hwA
  have hwN := (mem_filter.mp hwD).1
  have hnotR : w ∉ R := fun h => disjoint_left.mp hdAR hwA h
  refine ⟨(data w hwN).2.2,full w hwN,?_⟩
  ext z'
  rw [mem_singleton]
  constructor
  · intro h
    by_contra hn
    exact hnotR (mem_filter.mpr ⟨hwN,z',h,hn⟩)
  · intro h
    subst z'
    exact (mem_lowHits G w x).2 ⟨exw.symm,by omega⟩

theorem C5_two_clean_independent (hc : SevenCritical G) (h5 : AllC5 G)
    (hz : (ActualClean G).card = 2) {y q : V}
    (hy : y ∈ clmzC G) (hq : q ∈ clmzC G) : ¬ G.Adj y q := by
  classical
  intro e
  obtain ⟨x,s,hx,hs,exy,eys⟩ := h5 y hy
  obtain ⟨u,t,hu,ht,euq,eqt⟩ := h5 q hq
  have hy7 := ((mem_clmzC G y).1 hy).1
  have hq7 := ((mem_clmzC G q).1 hq).1
  have hxu : x ≠ u := by
    intro h
    subst u
    have h := C5_cubic_multiplicity_le_one_of_two_clean hc h5 hz hx
    have a : y ∈ (G.neighborFinset x).filter (fun w => w ∈ clmzC G) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset x y).2 exy,hy⟩
    have b : q ∈ (G.neighborFinset x).filter (fun w => w ∈ clmzC G) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset x q).2 euq,hq⟩
    exact e.ne (card_le_one.mp h y a q b)
  have hsx : s ≠ x := by intro h; rw [h,hx] at hs; omega
  have hxq : x ≠ q := by intro h; rw [h,hq7] at hx; omega
  have hyu : y ≠ u := by intro h; rw [← h,hy7] at hu; omega
  have hqs : q ≠ s := by intro h; rw [h,hs] at hq7; omega
  exact special_no_remote_le_four hc exy hx hy7 (by omega) hsx (by omega)
    hxq hxu hyu hqs eys e euq

/-- Sharpen the arithmetic gate using parity of the actual
integer receiver budget; k=7 is impossible even in the two-clean case. -/
theorem C5_two_clean_k_le_six (k p g : ℕ)
    (hjoint : 5*k + 3*g ≤ 14 + 6*p) (hpay : 2*p ≤ k) :
    k ≤ 6 := by omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.C5_two_clean_private_stars
#print axioms Main7A2.AuditSpecial.C5_two_clean_independent
#print axioms Main7A2.AuditSpecial.C5_two_clean_k_le_six
