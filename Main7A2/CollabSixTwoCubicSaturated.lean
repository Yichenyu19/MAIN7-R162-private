import Main7A2.CollabFourteenTable
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem full_nonfull_two_support_zero (hc : SixCritical G) {b : V}
    (hb3 : 3≤G.degree b) (hb5 : G.degree b≤5) :
    neighboursIn G (TwoSupports G) b=0 := by
  rw [r35c_neighboursIn_card]
  have he : (TwoSupports G).filter (G.Adj b)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨z,hz,ez⟩ := two_support_mem.mp (mem_filter.mp hq).1
    have h := two_owner_private hc hz ez.symm (mem_filter.mp hq).2.symm (by omega)
    rw [h,hz] at hb3
    omega
  rw [he,card_empty]
  norm_num

theorem two_cubic_saturated (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) :
    ∃ b, G.degree b=5 ∧ G.Adj a b ∧
      degreeClass G 5={b} ∧
      neighboursIn G (CleanSix G) b=2 ∧
      (∀ q∈activeSix G, G.Adj q b ∧ neighboursIn G (CleanSix G) q=3) ∧
      (∀ c∈CleanSix G, neighboursIn G (activeSix G) c+
        neighboursIn G ({b}:Finset V) c=2) := by
  classical
  let P := TwoSupports G
  let C := CleanSix G
  let R := activeSix G
  obtain ⟨hP,hC,hR⟩ := two_cubic_population hc h2 hQ ha
  obtain ⟨_,hrow,b,eb,hb⟩ := two_owners_cubic_row hc h2 hQ ha
  have hW := (two_cubic_five_count hc h2 hQ ha).1
  have hbW := (mem_degreeClass G b 5).2 hb
  have hWs : degreeClass G 5={b} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hbW) (by rw [card_singleton,hW])).symm
  have hPC : Disjoint P C := two_support_clean_disjoint hc
  have hPR : Disjoint (P∪C) R :=
    disjoint_left.mpr (fun _ hp hr => (mem_sdiff.mp hr).2 hp)
  have hRb : Disjoint R ({b}:Finset V) := by
    apply disjoint_left.mpr
    intro v hv h
    rw [mem_singleton] at h
    subst v
    have := (mem_filter.mp (mem_sdiff.mp hv).1).2
    omega
  have hPb : Disjoint P (R∪{b}) := by
    apply disjoint_left.mpr
    intro v hv h
    rcases mem_union.mp h with hr|hr
    · exact disjoint_left.mp hPR (mem_union_left _ hv) hr
    · rw [mem_singleton] at hr
      subst v
      obtain ⟨z,hz,e⟩ := two_support_mem.mp hv
      have := two_owner_full hc hz e
      omega
  have hcrow (c : V) (hcC : c∈C) :
      neighboursIn G R c+neighboursIn G ({b}:Finset V) c≤2 := by
    have h := disjoint_rows_le_degree (G:=G) P (R∪{b}) hPb c
    rw [neighboursIn_disjoint_union G hRb,two_cubic_clean_row hc h2 hQ ha hcC] at h
    have := hc.degree_le_six c
    omega
  have hcs := sum_le_sum (s:=C) hcrow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hcs
  change edgesBetween G C R+edgesBetween G C {b}≤(C.card:ℤ)*2 at hcs
  have hrrow (q : V) (hq : q∈R) : 3≤neighboursIn G C q :=
    two_cubic_active_clean hc h2 hQ ha hq
  have hrs := sum_le_sum (s:=R) hrrow
  simp only [sum_const,nsmul_eq_mul] at hrs
  change (R.card:ℤ)*3≤edgesBetween G R C at hrs
  rw [edgesBetween_comm G R C] at hrs
  have hbf := six_full_row_of_low hc eb.symm (by omega)
  rw [six_population_union hc,neighboursIn_disjoint_union G hPR,
    neighboursIn_disjoint_union G hPC,full_nonfull_two_support_zero hc (by omega) (by omega),zero_add] at hbf
  have hrb : neighboursIn G R b≤(R.card:ℤ) := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast card_filter_le R (G.Adj b)
  have hCb : edgesBetween G C {b}=neighboursIn G C b := by
    rw [edgesBetween_comm G C {b}]
    simp [edgesBetween]
  rw [hCb] at hcs
  change C.card=4 at hC
  change R.card=2 at hR
  have hc2 : neighboursIn G C b=2 := by omega
  have hr2 : neighboursIn G R b=2 := by omega
  have hRC : edgesBetween G R C=6 := by rw [edgesBetween_comm G R C]; omega
  have hRall : R.filter (G.Adj b)=R := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [r35c_neighboursIn_card] at hr2
    omega
  have hRrows (q : V) (hq : q∈R) : neighboursIn G C q=3 := by
    have hs : (∑ _q∈R,(3:ℤ)) = ∑ q∈R,neighboursIn G C q := by
      rw [show (∑ q∈R,neighboursIn G C q)=edgesBetween G R C from rfl,hRC]
      simp [hR]
    exact ((sum_eq_sum_iff_of_le hrrow).mp hs q hq).symm
  have hCrows (c : V) (hcC : c∈C) :
      neighboursIn G R c+neighboursIn G ({b}:Finset V) c=2 := by
    have hs : (∑ c∈C,(neighboursIn G R c+neighboursIn G ({b}:Finset V) c))=
        ∑ _c∈C,(2:ℤ) := by
      rw [sum_add_distrib]
      change edgesBetween G C R+edgesBetween G C {b} = _
      rw [← edgesBetween_comm G R C,hRC,hCb,hc2]
      simp [hC]
    exact (sum_eq_sum_iff_of_le hcrow).mp hs c hcC
  refine ⟨b,hb,eb,hWs,hc2,?_,hCrows⟩
  intro q hq
  change q∈R at hq
  exact ⟨(mem_filter.mp (hRall.symm ▸ hq)).2.symm,hRrows q hq⟩

end Main7A2.Collab
#print axioms Main7A2.Collab.full_nonfull_two_support_zero
#print axioms Main7A2.Collab.two_cubic_saturated
