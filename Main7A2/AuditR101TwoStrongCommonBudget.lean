import Main7A2.AuditR100OrdinaryFourStrong

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure TwoStrongCommonRoot (G : SimpleGraph V) [DecidableRel G.Adj] (x y h q : V) where
  edge : G.Adj x y
  dx : G.degree x = 6
  dy : G.degree y = 5
  dh : G.degree h = 6
  eh : G.Adj y h
  hx : h ≠ x
  dq : G.degree q = 7
  eq : G.Adj y q
  qx : q ≠ x
  arms : ∀ w, G.Adj y w → w ≠ x → w ≠ h → w ≠ q →
    G.degree w = 7 ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ G.Adj w z ∧ G.degree z ≤ 4

namespace TwoStrongCommonRoot
variable {x y h q : V} (R : TwoStrongCommonRoot G x y h q)
include R

theorem saturated (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y q) (hf : φ.colour f ∈ commonPresent φ) :
    (∀ w, G.Adj y w → w ≠ x → w ≠ h → w ≠ q → ∀ z, z ≠ x → z ≠ y →
      G.degree z ≤ 4 → ∀ g : (FanRoot G x y).Adj w z,
        φ.colour g ∈ commonPresent φ) ∧
    (∃ c ∈ commonPresent φ, φ.Missing h c) ∧
    (∀ c ∈ commonPresent φ, φ.Missing h c →
      φ.colour f ≠ c ∨ ∃ w z, G.Adj y w ∧ w ≠ x ∧ w ≠ h ∧ w ≠ q ∧
        z ≠ x ∧ z ≠ y ∧ G.degree z ≤ 4 ∧
        ∃ g : (FanRoot G x y).Adj w z, φ.colour g = c) := by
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
  have q_not_good {k : Fin 7} {L : SimpleGraph V} [DecidableRel L.Adj]
      (hLH : L ≤ φ.rootedRetention (univ.erase k))
      (hqk : φ.colour f = k) : q ∉ GoodSixSlots L y x := by
    intro hq
    have hqN := (mem_filter.mp hq).1
    have he := hLH ((L.mem_neighborFinset y q).1 hqN)
    rcases he with ⟨g,hg⟩ | hr
    · exact (mem_erase.mp hg).1 hqk
    · rw [SimpleGraph.edge_adj] at hr
      rcases hr.1 with hr | hr
      · exact R.edge.ne hr.1.symm
      · exact R.qx hr.2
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
    · by_cases hvq : v = q
      · subst v
        rw [hpair,mem_insert,mem_singleton] at hf
        rcases hf with hh | hh
        · exact q_not_good hFH hh hv
        · exact q_not_good hJH hh hw
      obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms v (hU v hv).1 (hU v hv).2.1 he hvq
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
  refine ⟨?_,?_,?_⟩
  · intro w ew hwx hwh hwq z hzx hzy hz g
    rcases hcover w ew hwx with hw | hw
    · rw [(hU w hw).2.2.2.2 z hzx hzy hz g]
      exact hcR
    · rw [(hW w hw).2.2.2.2 z hzx hzy hz g]
      exact hdR
  · rcases hcover h R.eh R.hx with hh | hh
    · exact ⟨c,hcR,(hU h hh).2.2.2.1 R.dh⟩
    · exact ⟨d,hdR,(hW h hh).2.2.2.1 R.dh⟩
  · intro k hk hhk
    by_cases hfk : φ.colour f = k
    · right
      have hcase {a : Fin 7} {K : Finset V}
          (hK : 2 ≤ K.card) (hh : h ∈ K) (hq : q ∉ K)
          (hdata : ∀ v ∈ K, G.Adj y v ∧ v ≠ x ∧ 6 ≤ G.degree v ∧
            (G.degree v = 6 → φ.Missing v a) ∧
            ∀ z, z ≠ x → z ≠ y → G.degree z ≤ 4 →
              ∀ g : (FanRoot G x y).Adj v z, φ.colour g = a) :
          ∃ w z, G.Adj y w ∧ w ≠ x ∧ w ≠ h ∧ w ≠ q ∧
            z ≠ x ∧ z ≠ y ∧ G.degree z ≤ 4 ∧
            ∃ g : (FanRoot G x y).Adj w z, φ.colour g = a := by
        obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
          (show ({h}:Finset V).card < K.card by simp; omega)
        have hwh : w ≠ h := fun he => hwn (by simp [he])
        have hwq : w ≠ q := fun he => hq (he ▸ hw)
        obtain ⟨ew,hwx,_,_,hleg⟩ := hdata w hw
        obtain ⟨_,z,hzx,hzy,ez,hz⟩ := R.arms w ew hwx hwh hwq
        let g : (FanRoot G x y).Adj w z := fanRoot_adj_of_ne ez hwx ew.ne.symm
        exact ⟨w,z,ew,hwx,hwh,hwq,hzx,hzy,hz,g,hleg z hzx hzy hz g⟩
      have huniq {a b : Fin 7} (ha : φ.Missing h a) (hb : φ.Missing h b) : a = b := by
        obtain ⟨m,hm⟩ := six_missing_singleton R.edge R.dh R.hx R.eh.ne.symm φ
        have ha' : a ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,ha⟩
        have hb' : b ∈ φ.retainedMissing univ h := mem_filter.mpr ⟨mem_univ _,hb⟩
        rw [hm,mem_singleton] at ha' hb'
        exact ha'.trans hb'.symm
      rcases hcover h R.eh R.hx with hh | hh
      · have he := huniq ((hU h hh).2.2.2.1 R.dh) hhk
        exact he ▸ hcase hF hh (q_not_good hFH (hfk.trans he.symm)) hU
      · have he := huniq ((hW h hh).2.2.2.1 R.dh) hhk
        exact he ▸ hcase hJ hh (q_not_good hJH (hfk.trans he.symm)) hW
    · exact .inl hfk

end TwoStrongCommonRoot
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.TwoStrongCommonRoot.saturated
