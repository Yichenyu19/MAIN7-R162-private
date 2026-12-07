import Main7A2.AuditR101TwoStrongCommonForm
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Fixed physical arms of the two-strong configuration. -/
structure ResidualArms (G : SimpleGraph V) [DecidableRel G.Adj] (x y h q w v z u : V) where
  root : TwoStrongCommonRoot G x y h q
  hwx : w ≠ x
  hvx : v ≠ x
  hwh : w ≠ h
  hvh : v ≠ h
  hwq : w ≠ q
  hvq : v ≠ q
  hwv : w ≠ v
  ew : G.Adj y w
  ev : G.Adj y v
  ez : G.Adj w z
  eu : G.Adj v u
  hzx : z ≠ x
  hzy : z ≠ y
  hux : u ≠ x
  huy : u ≠ y
  dz : G.degree z ≤ 4
  du : G.degree u ≤ 4

namespace ResidualArms
variable {x y h q w v z u : V} (P : ResidualArms G x y h q w v z u)
include P

theorem f : (FanRoot G x y).Adj y q := (fanRoot_adj_of_ne P.root.eq.symm P.root.qx P.root.eq.ne.symm).symm
theorem l : (FanRoot G x y).Adj y h := (fanRoot_adj_of_ne P.root.eh.symm P.root.hx P.root.eh.ne.symm).symm
theorem a : (FanRoot G x y).Adj y w := (fanRoot_adj_of_ne P.ew.symm P.hwx P.ew.ne.symm).symm
theorem j : (FanRoot G x y).Adj y v := (fanRoot_adj_of_ne P.ev.symm P.hvx P.ev.ne.symm).symm
theorem g : (FanRoot G x y).Adj w z := fanRoot_adj_of_ne P.ez P.hwx P.ew.ne.symm
theorem k : (FanRoot G x y).Adj v u := fanRoot_adj_of_ne P.eu P.hvx P.ev.ne.symm

theorem hq_ne : h ≠ q := by
  intro e
  have hh := P.root.dh
  rw [e,P.root.dq] at hh
  omega

theorem physical_stems :
    (G.neighborFinset y).erase x = {h,q,w,v} := by
  classical
  have hsub : ({h,q,w,v}:Finset V) ⊆ (G.neighborFinset y).erase x := by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with hr | hr | hr | hr
    · subst r; exact mem_erase.mpr ⟨P.root.hx,(G.mem_neighborFinset y h).2 P.root.eh⟩
    · subst r; exact mem_erase.mpr ⟨P.root.qx,(G.mem_neighborFinset y q).2 P.root.eq⟩
    · subst r; exact mem_erase.mpr ⟨P.hwx,(G.mem_neighborFinset y w).2 P.ew⟩
    · subst r; exact mem_erase.mpr ⟨P.hvx,(G.mem_neighborFinset y v).2 P.ev⟩
  symm
  apply eq_of_subset_of_card_le hsub
  rw [card_erase_of_mem ((G.mem_neighborFinset y x).2 P.root.edge.symm),
    SimpleGraph.card_neighborFinset_eq_degree,P.root.dy]
  simp [card_insert_of_notMem,P.hq_ne,P.hwh.symm,P.hvh.symm,P.hwq.symm,P.hvq.symm,P.hwv]

/-- Every deletion of a common colour needs two physical good stems.
This is the graph-level capacity interface, including whether a stem
is itself deleted. -/
theorem projection (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) :
    ∃ K : Finset V, K ⊆ {h,q,w,v} ∧ 2 ≤ K.card ∧
      (h ∈ K → φ.Missing h c ∧ φ.colour P.l ≠ c) ∧
      (q ∈ K → φ.colour P.f ≠ c) ∧
      (w ∈ K → φ.colour P.g = c ∧ φ.colour P.a ≠ c) ∧
      (v ∈ K → φ.colour P.k = c ∧ φ.colour P.j ≠ c) := by
  classical
  obtain ⟨F,hFH,_,_,hcap,hF⟩ := r99_single_good_five_side hc P.root.edge P.root.dx P.root.dy φ c hcR
  let K := GoodSixSlots F y x
  have hd (r : V) (hr : r ∈ K) := r99_good_five_transfer P.root.edge φ hFH hcap hr
  have hsub : K ⊆ {h,q,w,v} := by
    rw [← P.physical_stems]
    intro r hr
    exact mem_erase.mpr ⟨(hd r hr).2.1,(G.mem_neighborFinset y r).2 (hd r hr).1⟩
  have hstem {r : V} (hr : r ∈ K) (f : (FanRoot G x y).Adj y r) : φ.colour f ≠ c := by
    have hrN := (mem_filter.mp hr).1
    have e := hFH ((F.mem_neighborFinset y r).1 hrN)
    rcases e with ⟨g,hg⟩ | he
    · exact (mem_erase.mp hg).1
    · rw [SimpleGraph.edge_adj] at he
      rcases he.1 with he | he
      · exact False.elim (P.root.edge.ne he.1.symm)
      · exact False.elim ((hd r hr).2.1 he.2)
  refine ⟨K,hsub,hF,?_,?_,?_,?_⟩
  · intro hh
    exact ⟨(hd h hh).2.2.2.1 P.root.dh,hstem hh P.l⟩
  · exact fun hq => hstem hq P.f
  · intro hw
    exact ⟨(hd w hw).2.2.2.2 z P.hzx P.hzy P.dz P.g,hstem hw P.a⟩
  · intro hv
    exact ⟨(hd v hv).2.2.2.2 u P.hux P.huy P.du P.k,hstem hv P.j⟩

/-- Once the two arm colours are different from a common colour,
the projection must use both other stems. -/
theorem force_six (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ)
    (hg : φ.colour P.g ≠ c) (hk : φ.colour P.k ≠ c ∨ φ.colour P.j = c) :
    φ.Missing h c ∧ φ.colour P.l ≠ c := by
  obtain ⟨K,hsub,hK,hh,_,hw,hv⟩ := P.projection hc φ hcR
  have hnW : w ∉ K := fun h => hg (hw h).1
  have hnV : v ∉ K := fun h => hk.elim (fun hn => hn (hv h).1) (fun he => (hv h).2 he)
  have hhK : h ∈ K := by
    by_contra hn
    have hsmall : K ⊆ {q} := by
      intro r hr
      have hr' := hsub hr
      simp only [mem_insert,mem_singleton] at hr' ⊢
      rcases hr' with rfl | rfl | rfl | rfl
      · exact False.elim (hn hr)
      · rfl
      · exact False.elim (hnW hr)
      · exact False.elim (hnV hr)
    have h := card_le_card hsmall
    rw [card_singleton] at h
    omega
  exact hh hhK

theorem force_other_arm (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) (hl : φ.colour P.l = c)
    (hg : φ.colour P.g ≠ c) : φ.colour P.k = c := by
  obtain ⟨K,hsub,hK,hh,_,hw,hv⟩ := P.projection hc φ hcR
  have hnH : h ∉ K := fun h => (hh h).2 hl
  have hnW : w ∉ K := fun h => hg (hw h).1
  have hvK : v ∈ K := by
    by_contra hn
    have hsmall : K ⊆ {q} := by
      intro r hr
      have hr' := hsub hr
      simp only [mem_insert,mem_singleton] at hr' ⊢
      rcases hr' with rfl | rfl | rfl | rfl
      · exact False.elim (hnH hr)
      · rfl
      · exact False.elim (hnW hr)
      · exact False.elim (hn hr)
    have h := card_le_card hsmall
    rw [card_singleton] at h
    omega
  exact (hv hvK).1

end ResidualArms
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.ResidualArms.physical_stems
#print axioms Main7A2.AuditSpecial.ResidualArms.projection
#print axioms Main7A2.AuditSpecial.ResidualArms.force_six
#print axioms Main7A2.AuditSpecial.ResidualArms.force_other_arm
