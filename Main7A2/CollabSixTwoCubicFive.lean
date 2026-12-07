import Main7A2.CollabSixTwoCubicSlots
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.Collab
open SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem disjoint_rows_le_degree (A B : Finset V) (h : Disjoint A B) (v : V) :
    neighboursIn G A v+neighboursIn G B v≤(G.degree v:ℤ) := by
  rw [← neighboursIn_disjoint_union G h,← neighboursIn_univ G v]
  exact SixSupport.nin_mono G (subset_univ _) v

theorem two_cubic_five_count (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {a : V} (ha : G.degree a=3) :
    (degreeClass G 5).card=1 ∧ Fintype.card V=14 := by
  classical
  let P := TwoSupports G
  let C := CleanSix G
  let R := activeSix G
  let W := degreeClass G 5
  obtain ⟨hP,hC,hR⟩ := two_cubic_population hc h2 hQ ha
  obtain ⟨_,hrow,b,eb,hb⟩ := two_owners_cubic_row hc h2 hQ ha
  have hdP (q : V) (hq : q∈P) : G.degree q=6 := by
    obtain ⟨z,hz,ez⟩ := two_support_mem.mp hq
    exact two_owner_full hc hz ez
  have hdC (q : V) (hq : q∈C) : G.degree q=6 :=
    (mem_degreeClass G q 6).1 (mem_filter.mp hq).1
  have hdR (q : V) (hq : q∈R) : G.degree q=6 := (mem_filter.mp (mem_sdiff.mp hq).1).2
  have hdW (q : V) (hq : q∈W) : G.degree q=5 := (mem_degreeClass G q 5).1 hq
  have hPR : Disjoint P R := disjoint_left.mpr (fun _ hp hr => (mem_sdiff.mp hr).2 (mem_union_left _ hp))
  have hCR : Disjoint C R := disjoint_left.mpr (fun _ hp hr => (mem_sdiff.mp hr).2 (mem_union_right _ hp))
  have hRW : Disjoint R W := disjoint_left.mpr (fun q hr hw => by have := hdR q hr; have := hdW q hw; omega)
  have hPW : Disjoint P (R∪W) := by
    apply disjoint_left.mpr
    intro q hp h
    rcases mem_union.mp h with hr|hw
    · exact disjoint_left.mp hPR hp hr
    · have := hdP q hp
      have := hdW q hw
      omega
  have hcrow (q : V) (hq : q∈C) :
      neighboursIn G R q+neighboursIn G W q≤2 := by
    have h := disjoint_rows_le_degree (G:=G) P (R∪W) hPW q
    rw [neighboursIn_disjoint_union G hRW,two_cubic_clean_row hc h2 hQ ha hq] at h
    have := hdC q hq
    omega
  have hcs := sum_le_sum (s:=C) hcrow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hcs
  change edgesBetween G C R+edgesBetween G C W≤(C.card:ℤ)*2 at hcs
  have hrs := sum_le_sum (s:=R) (fun q hq => two_cubic_active_clean hc h2 hQ ha hq)
  simp only [sum_const,nsmul_eq_mul] at hrs
  change (R.card:ℤ)*3≤edgesBetween G R C at hrs
  rw [edgesBetween_comm G R C] at hrs
  have hQW : Disjoint (degreeVertices G 6) W := by
    apply disjoint_left.mpr
    intro q hq hw
    have := (mem_filter.mp hq).2
    have := hdW q hw
    omega
  have hQa : Disjoint (degreeVertices G 6 ∪ W) ({a}:Finset V) := by
    apply disjoint_left.mpr
    intro q hq he
    rw [mem_singleton] at he
    subst q
    rcases mem_union.mp hq with hq|hq
    · have := (mem_filter.mp hq).2
      omega
    · have := hdW a hq
      omega
  have hrrow (q : V) (hq : q∈R) : neighboursIn G W q≤1 := by
    have hq' : q∈activeSix G := hq
    have e := ((G.mem_neighborFinset a q).mp (mem_filter.mp (hrow.symm ▸ hq')).1).symm
    have hv := six_full_row_of_low hc e (by omega)
    have h := disjoint_rows_le_degree (G:=G) (degreeVertices G 6 ∪ W) {a} hQa q
    rw [neighboursIn_disjoint_union G hQW] at h
    have he : neighboursIn G ({a}:Finset V) q=1 := by
      rw [r35c_neighboursIn_card,filter_singleton,if_pos e,card_singleton]
      norm_num
    rw [he] at h
    have := hdR q hq
    omega
  have hws := sum_le_sum (s:=R) hrrow
  simp only [sum_const,nsmul_eq_mul] at hws
  change edgesBetween G R W≤(R.card:ℤ)*1 at hws
  have hwrow (w : V) (hw : w∈W) :
      2≤neighboursIn G C w+neighboursIn G R w := by
    have h := full_neighbours_two hc w
    have he : (G.neighborFinset w).filter (fun q=>G.degree q=6)=
        (degreeVertices G 6).filter (G.Adj w) := by
      ext q
      simp [degreeVertices,and_comm]
    rw [he] at h
    have hh : 2≤neighboursIn G (degreeVertices G 6) w := by
      rw [r35c_neighboursIn_card]; exact_mod_cast h
    have hp : neighboursIn G P w=0 := by
      rw [r35c_neighboursIn_card]
      have hf : P.filter (G.Adj w)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        obtain ⟨z,hz,ez⟩ := two_support_mem.mp (mem_filter.mp hq).1
        have he := two_owner_private hc hz ez.symm (mem_filter.mp hq).2.symm (by have := hdW w hw; omega)
        have hh := hdW w hw
        rw [he,hz] at hh
        omega
      rw [hf,card_empty]
      norm_num
    have hd : Disjoint (P∪C) R := disjoint_left.mpr (fun _ hp hr => (mem_sdiff.mp hr).2 hp)
    rw [six_population_union hc,neighboursIn_disjoint_union G hd,
      neighboursIn_disjoint_union G (two_support_clean_disjoint hc),hp,zero_add] at hh
    exact hh
  have htotal := sum_le_sum (s:=W) hwrow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at htotal
  change (W.card:ℤ)*2≤edgesBetween G W C+edgesBetween G W R at htotal
  rw [edgesBetween_comm G W C,edgesBetween_comm G W R] at htotal
  change C.card=4 at hC
  change R.card=2 at hR
  have hW : W.card≤2 := by omega
  obtain ⟨h3,h4,h6,hx⟩ := two_owners_cubic_profile hc h2 hQ ha
  have hn := order_layers hc
  rw [inducedExcess_univ_eq_twice_edges_sub] at hx
  unfold vertexCount at hx
  change (degreeClass G 5).card≤2 at hW
  omega

end Main7A2.Collab
#print axioms Main7A2.Collab.disjoint_rows_le_degree
#print axioms Main7A2.Collab.two_cubic_five_count
