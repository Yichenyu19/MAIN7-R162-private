import Main7A2.AuditR99NearSixAnyClosed
import Main7A2.AuditFiveSixSingleDichotomy
import Main7A2.AuditR88TwoProjectionPhysical
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The previously missing lower-centre version of the single-colour
projection: two good actual neighbours of the five-side. -/
theorem r99_single_good_five_side (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (c : Fin 7) (hc' : c ∈ commonPresent φ) :
    ∃ F ≤ φ.rootedRetention (univ.erase c), EdgeMinimalObstruction F 6 ∧ F.Adj x y ∧
      (∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6) ∧
      2 ≤ (GoodSixSlots F y x).card := by
  classical
  obtain ⟨F,hFH,hF,hroot,hxl,hxh,hyl,hyh,hsum,hcap,_⟩ :=
    five_six_single_kernel_capacity hc e hx hy φ c hc'
  have hfmax (v : V) : F.degree v ≤ 6 :=
    (SimpleGraph.degree_le_of_le hFH (v := v)).trans (hcap v)
  refine ⟨F,hFH,hF,hroot,hcap,?_⟩
  by_cases ht : F.degree x + F.degree y = 8
  · obtain ⟨ψ⟩ := hF.colour_delete_edge hroot
    have hsub : (F.neighborFinset y).erase x ⊆ GoodSixSlots F y x := by
      intro w hw
      obtain ⟨hwx,hwN⟩ := mem_erase.mp hw
      have ew := (F.mem_neighborFinset y w).1 hwN
      have hwF := AuditTight.tight_other_full hF hfmax hroot.symm (by omega) ew hwx
      refine mem_filter.mpr ⟨hwN,hwx,hwF,?_⟩
      intro z hzy hzx ez
      have h := tight_path_full_of_second_nonfull hF.uncolourable hroot
        ht (by omega) hwx.symm hzx.symm hzy.symm ew ez.symm ψ
      omega
    have h := card_le_card hsub
    rw [card_erase_of_mem ((F.mem_neighborFinset y x).2 hroot.symm),SimpleGraph.card_neighborFinset_eq_degree] at h
    omega
  · have h := r99_nearGoodSix_any F hF hfmax hroot (by omega) (by omega) (by omega)
    omega

/-- A good physical lower-centre stem transfers to the host, with
a six-stem vacancy or a strong arm deleted in the chosen colour. -/
theorem r99_good_five_transfer
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    {w : V} (hw : w ∈ GoodSixSlots F y x) :
    G.Adj y w ∧ w ≠ x ∧ 6 ≤ G.degree w ∧
      (G.degree w = 6 → φ.Missing w c) ∧
      ∀ z, z ≠ x → z ≠ y → G.degree z ≤ 4 →
        ∀ g : (FanRoot G x y).Adj w z, φ.colour g = c := by
  classical
  have hFG : F ≤ G := hFH.trans (common_retained_le e φ _)
  obtain ⟨hwN,hwx,hw6,hgood⟩ := mem_filter.mp hw
  have ew := hFG ((F.mem_neighborFinset y w).1 hwN)
  have hd := SimpleGraph.degree_le_of_le hFG (v := w)
  refine ⟨ew,hwx,by omega,?_,?_⟩
  · intro h6
    by_contra hn
    have hh := r85_present_retention_degree e φ c hn
    have hl := SimpleGraph.degree_le_of_le hFH (v := w)
    omega
  · intro z hzx hzy hz g
    rcases single_good_support_transfer e φ c hFH hcap hw6 hzx.symm hzy.symm
      (by omega : G.degree z ≤ 5) g (hgood z hzy hzx) with h | h
    · exact h
    · omega

/-- In the saturated double-six case, all four stems supply
one good incidence across the two real single-colour kernels.
Every strong leg is therefore common-coloured; the other six
stem misses a common colour used by at least one strong arm. -/
structure TripleStrongRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y h : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  dh : G.degree h = 6
  eh : G.Adj y h
  hx : h ≠ x
  arms : ∀ w, G.Adj y w → w ≠ x → w ≠ h →
    G.degree w = 7 ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4

namespace TripleStrongRoot
variable {x y h : V} (R : TripleStrongRoot G x y h)
include R

theorem saturated (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    (∀ w, G.Adj y w → w ≠ x → w ≠ h → ∀ z, z ≠ x → z ≠ y →
      G.degree z ≤ 4 → ∀ g : (FanRoot G x y).Adj w z,
        φ.colour g ∈ commonPresent φ) ∧
    (∃ c ∈ commonPresent φ, φ.Missing h c ∧
      ∃ w z, G.Adj y w ∧ w ≠ x ∧ w ≠ h ∧ z ≠ x ∧ z ≠ y ∧
        G.degree z ≤ 4 ∧ ∃ g : (FanRoot G x y).Adj w z, φ.colour g = c) := by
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
    by_cases he : v = h
    · subst v
      have hm := (hU h hv).2.2.2.1 R.dh
      have hm' := (hW h hw).2.2.2.1 R.dh
      obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.dh R.hx R.eh.ne.symm φ
      have hc' : c ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hm⟩
      have hd' : d ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hm'⟩
      rw [ha,mem_singleton] at hc' hd'
      exact hcd (hc'.trans hd'.symm)
    · obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms v (hU v hv).1 (hU v hv).2.1 he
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
  have hcover (v : V) (ev : G.Adj y v) (hvx : v ≠ x) : v ∈ U ∨ v ∈ W := by
    apply mem_union.mp
    rw [hun]
    exact mem_erase.mpr ⟨hvx,(G.mem_neighborFinset y v).2 ev⟩
  refine ⟨?_,?_⟩
  · intro v ev hvx hvh z hzx hzy hz g
    rcases hcover v ev hvx with hv | hv
    · rw [(hU v hv).2.2.2.2 z hzx hzy hz g]
      exact hcR
    · rw [(hW v hv).2.2.2.2 z hzx hzy hz g]
      exact hdR
  have hxcase {r : Fin 7} {K : Finset V} (hr : r ∈ commonPresent φ)
      (hK : 2 ≤ K.card) (hh : h ∈ K)
      (hdata : ∀ v ∈ K, G.Adj y v ∧ v ≠ x ∧ 6 ≤ G.degree v ∧
        (G.degree v = 6 → φ.Missing v r) ∧
        ∀ z, z ≠ x → z ≠ y → G.degree z ≤ 4 →
          ∀ g : (FanRoot G x y).Adj v z, φ.colour g = r) :
      ∃ r ∈ commonPresent φ, φ.Missing h r ∧
        ∃ w z, G.Adj y w ∧ w ≠ x ∧ w ≠ h ∧ z ≠ x ∧ z ≠ y ∧
          G.degree z ≤ 4 ∧ ∃ g : (FanRoot G x y).Adj w z, φ.colour g = r := by
    obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({h}:Finset V).card < K.card by simp; omega)
    have hwh : w ≠ h := fun he => hwn (by simp [he])
    obtain ⟨ew,hwx,_,_,hleg⟩ := hdata w hw
    obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms w ew hwx hwh
    let g : (FanRoot G x y).Adj w z := fanRoot_adj_of_ne ez hwx ew.ne.symm
    exact ⟨r,hr,(hdata h hh).2.2.2.1 R.dh,w,z,ew,hwx,hwh,hzx,hzy,hz,g,hleg z hzx hzy hz g⟩
  rcases hcover h R.eh R.hx with hh | hh
  · exact hxcase hcR hF hh hU
  · exact hxcase hdR hJ hh hW

end TripleStrongRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r99_single_good_five_side
#print axioms Main7A2.AuditSpecial.r99_good_five_transfer
#print axioms Main7A2.AuditSpecial.TripleStrongRoot.saturated
