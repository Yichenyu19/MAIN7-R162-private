import Main7A2.AuditR99SigmaReceiverClosed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure FourStrongRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  arms : ∀ w, G.Adj y w → w ≠ x →
    G.degree w = 7 ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4

namespace FourStrongRoot
variable {x y : V} (R : FourStrongRoot G x y)
include R

theorem arm_common (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∀ w, G.Adj y w → w ≠ x → ∀ z, z ≠ x → z ≠ y →
      G.degree z ≤ 4 → ∀ g : (FanRoot G x y).Adj w z,
        φ.colour g ∈ commonPresent φ := by
  classical
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  obtain ⟨c,d,hcd,hpair⟩ := card_eq_two.mp (show (commonPresent φ).card = 2 by omega)
  have hcR : c ∈ commonPresent φ := by rw [hpair]; simp
  have hdR : d ∈ commonPresent φ := by rw [hpair]; simp
  obtain ⟨F,hFH,_,_,hcapF,hF⟩ := r99_single_good_five_side hc R.edge R.dx R.dy φ c hcR
  obtain ⟨J,hJH,_,_,hcapJ,hJ⟩ := r99_single_good_five_side hc R.edge R.dx R.dy φ d hdR
  let A := (G.neighborFinset y).erase x
  let U := GoodSixSlots F y x
  let W := GoodSixSlots J y x
  have ha : A.card = 4 := by
    dsimp [A]
    rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 R.edge.symm),SimpleGraph.card_neighborFinset_eq_degree,R.dy]
  have hU (v : V) (hv : v ∈ U) := r99_good_five_transfer R.edge φ hFH hcapF hv
  have hW (v : V) (hv : v ∈ W) := r99_good_five_transfer R.edge φ hJH hcapJ hv
  have hsubU : U ⊆ A := fun v hv => mem_erase.mpr ⟨(hU v hv).2.1,(G.mem_neighborFinset y v).2 (hU v hv).1⟩
  have hsubW : W ⊆ A := fun v hv => mem_erase.mpr ⟨(hW v hv).2.1,(G.mem_neighborFinset y v).2 (hW v hv).1⟩
  have hdis : Disjoint U W := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms v (hU v hv).1 (hU v hv).2.1
    let g : (FanRoot G x y).Adj v z := fanRoot_adj_of_ne ez (hU v hv).2.1 (hU v hv).1.ne.symm
    have h1 := (hU v hv).2.2.2.2 z hzx hzy hz g
    have h2 := (hW v hw).2.2.2.2 z hzx hzy hz g
    exact hcd (h1.symm.trans h2)
  have hun : U ∪ W = A := by
    apply eq_of_subset_of_card_le (union_subset hsubU hsubW)
    rw [card_union_of_disjoint hdis,ha]
    change 2 ≤ U.card at hF
    change 2 ≤ W.card at hJ
    omega
  intro v ev hvx z hzx hzy hz g
  have hv : v ∈ U ∪ W := by rw [hun]; exact mem_erase.mpr ⟨hvx,(G.mem_neighborFinset y v).2 ev⟩
  rcases mem_union.mp hv with hv | hv
  · rw [(hU v hv).2.2.2.2 z hzx hzy hz g]
    exact hcR
  · rw [(hW v hv).2.2.2.2 z hzx hzy hz g]
    exact hdR

/-- Every common colour occurs on two distinct physical strong stems. -/
theorem two_arms_of_common (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) :
    ∃ w v z t, w ≠ v ∧ G.Adj y w ∧ w ≠ x ∧ G.Adj y v ∧ v ≠ x ∧
      z ≠ x ∧ z ≠ y ∧ t ≠ x ∧ t ≠ y ∧ G.degree z ≤ 4 ∧ G.degree t ≤ 4 ∧
      ∃ (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v t),
        φ.colour g = c ∧ φ.colour l = c := by
  classical
  obtain ⟨F,hFH,_,_,hcap,hF⟩ := r99_single_good_five_side hc R.edge R.dx R.dy φ c hcR
  let U := GoodSixSlots F y x
  change 2 ≤ U.card at hF
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨v,hv,hvn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({w}:Finset V).card < U.card by simp; omega)
  have hwv : w ≠ v := fun he => hvn (by simp [he])
  have hW := r99_good_five_transfer R.edge φ hFH hcap hw
  have hV := r99_good_five_transfer R.edge φ hFH hcap hv
  obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms w hW.1 hW.2.1
  obtain ⟨_,t,htx,hty,et,ht⟩ := R.arms v hV.1 hV.2.1
  let g : (FanRoot G x y).Adj w z := fanRoot_adj_of_ne ez hW.2.1 hW.1.ne.symm
  let l : (FanRoot G x y).Adj v t := fanRoot_adj_of_ne et hV.2.1 hV.1.ne.symm
  exact ⟨w,v,z,t,hwv,hW.1,hW.2.1,hV.1,hV.2.1,hzx,hzy,htx,hty,hz,ht,g,l,
    hW.2.2.2.2 z hzx hzy hz g,hV.2.2.2.2 t htx hty ht l⟩

theorem arm_lock (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w z r : V} (ew : G.Adj y w) (hwx : w ≠ x)
    (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (g : (FanRoot G x y).Adj w z) {m : Fin 7}
    (hr : r = x ∨ r = y) (hm : φ.Missing r m) :
    (φ.twoColour m (φ.colour g)).Reachable z r := by
  classical
  by_contra hn
  let c := φ.colour g
  have hcR := R.arm_common hc φ w ew hwx z hzx hzy hz g
  let ψ := φ.kempeSwap m c z
  have hR := common_outside_swap_preserve hc R.edge φ hcR hr hm hn
  have hg : ψ.colour g = m := by
    rw [ψ.symmetric g,φ.kempeSwap_colour_of_reachable _ _ g.symm SimpleGraph.Reachable.rfl,
      φ.symmetric g.symm]
    exact Equiv.swap_apply_right m c
  have hnew := R.arm_common hc ψ w ew hwx z hzx hzy hz g
  rw [hR,hg] at hnew
  rcases hr with rfl | rfl
  · exact (mem_filter.mp hnew).2.1 hm
  · exact (mem_filter.mp hnew).2.2 hm

/-- Two same-colour arms cannot share a vacancy missing at either root. -/
theorem no_shared_outside (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w v z t r : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v t)
    (he : φ.colour g = φ.colour l) {m : Fin 7}
    (hr : r = x ∨ r = y) (hm : φ.Missing r m)
    (hmz : φ.Missing z m) (hmt : φ.Missing t m) : False := by
  classical
  have hzt : z ≠ t := by
    intro h
    subst t
    exact φ.proper g.symm l.symm hwv
      ((φ.symmetric g.symm).trans (he.trans (φ.symmetric l.symm).symm))
  have hcr := R.arm_common hc φ w ew hwx z hzx hzy hz g
  have hp : ¬ φ.Missing r (φ.colour g) := by
    rcases hr with rfl | rfl
    · exact (mem_filter.mp hcr).2.1
    · exact (mem_filter.mp hcr).2.2
  have hzr : z ≠ r := by rcases hr with rfl | rfl <;> assumption
  have htr : t ≠ r := by rcases hr with rfl | rfl <;> assumption
  have hlz := R.arm_lock hc φ ew hwx hzx hzy hz g hr hm
  have hlt := R.arm_lock hc φ ev hvx htx hty ht l hr hm
  rw [← he] at hlt
  exact φ.three_kempe_ends_separate hzr.symm htr.symm hzt
    (NearOrbit.endpoint_of_missing_present φ hm hp)
    (NearOrbit.endpoint_of_missing_present φ hmz (fun h => h g.symm (φ.symmetric g.symm)))
    (NearOrbit.endpoint_of_missing_present φ hmt (fun h => h l.symm ((φ.symmetric l.symm).trans he.symm)))
    hlz.symm hlt.symm

end FourStrongRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.FourStrongRoot.arm_common
#print axioms Main7A2.AuditSpecial.FourStrongRoot.two_arms_of_common
#print axioms Main7A2.AuditSpecial.FourStrongRoot.arm_lock
#print axioms Main7A2.AuditSpecial.FourStrongRoot.no_shared_outside
