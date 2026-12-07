import Main7A2.R85CCubicRows
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.SixDensityLocal
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem two_two_cubic_clean_saturation (hc : SixCritical G)
    (h2 : (degreeClass G 2).card=2) (hQ : (degreeClass G 6).card≤10)
    {v b : V} (hv : G.degree v=3) (hb : G.degree b=5) (e : G.Adj b v) :
    (∀ q∈FreeFull G, neighboursIn G (CleanSix G) q=3) ∧
    neighboursIn G (CleanSix G) b=2 ∧
    (∀ c∈CleanSix G, G.neighborFinset c ⊆ TwoSupports G ∪ insert b (FreeFull G)) := by
  classical
  obtain ⟨_,hc4,hF,hrow⟩ := two_two_other_low_profile hc h2 hQ (v:=v) (by omega) (by omega)
  let C := CleanSix G
  let S := TwoSupports G
  let F := FreeFull G
  let D := insert b F
  have hS : S.card=4 := by change (TwoSupports G).card=4; rw [two_support_card hc,h2]
  have hbF : b∉F := by
    intro h
    have hh := (mem_degreeClass G b 6).1 (mem_sdiff.mp h).1
    omega
  have hcross (q : V) (hq : q∈S) (c : V) (hc' : c∈C) : G.Adj q c := by
    obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
    have hh := two_support_clean_row hc ha ea
    have he : C.filter (G.Adj q)=C := eq_of_subset_of_card_le (filter_subset _ _) (by
      change 4≤(C.filter (G.Adj q)).card at hh
      change C.card=4 at hc4
      omega)
    exact (mem_filter.mp (he.symm ▸ hc')).2
  have hdis : Disjoint S D := by
    apply disjoint_left.mpr
    intro q hq hd
    rcases mem_insert.mp hd with he | he
    · subst q
      obtain ⟨a,ha,ea⟩ := two_support_mem.mp hq
      have hh := two_owner_full hc ha ea
      omega
    · exact (mem_sdiff.mp he).2 (mem_union_left _ hq)
  have hup (c : V) (hc' : c∈C) : neighboursIn G D c≤2 := by
    have hs : S ⊆ G.neighborFinset c := fun q hq => (G.mem_neighborFinset c q).2 (hcross q hq c hc').symm
    have hd : D.filter (G.Adj c) ⊆ G.neighborFinset c := fun w hw => (G.mem_neighborFinset c w).2 (mem_filter.mp hw).2
    have hd' : Disjoint S (D.filter (G.Adj c)) := disjoint_of_subset_right (filter_subset _ _) hdis
    have hh := card_le_card (union_subset hs hd)
    rw [card_union_of_disjoint hd',hS,SimpleGraph.card_neighborFinset_eq_degree] at hh
    have hc6 := (mem_degreeClass G c 6).1 (mem_filter.mp hc').1
    rw [r35c_neighboursIn_card]
    omega
  have hcap := sum_le_sum (s:=C) hup
  simp only [sum_const,nsmul_eq_mul] at hcap
  change edgesBetween G C D≤((C.card:ℤ))*2 at hcap
  rw [edgesBetween_comm G C D] at hcap
  change C.card=4 at hc4
  rw [hc4] at hcap
  norm_num at hcap
  have hlo (q : V) (hq : q∈F) : 3≤neighboursIn G C q :=
    cubic_free_clean_row hc h2 hQ hv hq
  have hbmin : 2≤neighboursIn G C b := cubic_five_clean_row hc h2 hQ hv hb e
  have hsum := sum_le_sum (s:=F) hlo
  simp only [sum_const,nsmul_eq_mul] at hsum
  change F.card=2 at hF
  rw [hF] at hsum
  norm_num at hsum
  have he : edgesBetween G D C=neighboursIn G C b+∑ q∈F, neighboursIn G C q := by
    unfold edgesBetween D
    rw [sum_insert hbF]
  have hb2 : neighboursIn G C b=2 := by omega
  have htotal : edgesBetween G D C=8 := by omega
  have hFsum : (∑ q∈F, neighboursIn G C q)=6 := by omega
  have hrowF (q : V) (hq : q∈F) : neighboursIn G C q=3 := by
    have hh := sum_le_sum (s:=F.erase q) (fun w hw => hlo w (mem_erase.mp hw).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hq,hF] at hh
    norm_num at hh
    have hh' := sum_erase_add (f:=neighboursIn G C) F hq
    have := hlo q hq
    omega
  refine ⟨hrowF,hb2,?_⟩
  intro c hc' w hw
  have hh := sum_le_sum (s:=C.erase c) (fun z hz => hup z (mem_erase.mp hz).2)
  simp only [sum_const,nsmul_eq_mul] at hh
  have hce : (C.erase c).card=3 := by rw [card_erase_of_mem hc',hc4]
  rw [hce] at hh
  norm_num at hh
  have hsum' := sum_erase_add (f:=neighboursIn G D) C hc'
  change (∑ z∈C.erase c, neighboursIn G D z)+neighboursIn G D c=edgesBetween G C D at hsum'
  rw [edgesBetween_comm G C D,htotal] at hsum'
  have hcd : neighboursIn G D c=2 := by have := hup c hc'; omega
  have hs : S⊆G.neighborFinset c := fun q hq => (G.mem_neighborFinset c q).2 (hcross q hq c hc').symm
  have hd : D.filter (G.Adj c)⊆G.neighborFinset c := fun z hz => (G.mem_neighborFinset c z).2 (mem_filter.mp hz).2
  have hd' : Disjoint S (D.filter (G.Adj c)) := disjoint_of_subset_right (filter_subset _ _) hdis
  have hEq : S ∪ D.filter (G.Adj c)=G.neighborFinset c := by
    apply eq_of_subset_of_card_le (union_subset hs hd)
    rw [card_union_of_disjoint hd',hS,SimpleGraph.card_neighborFinset_eq_degree]
    have hc6 := (mem_degreeClass G c 6).1 (mem_filter.mp hc').1
    rw [r35c_neighboursIn_card] at hcd
    omega
  rw [← hEq] at hw
  exact mem_union.mpr ((mem_union.mp hw).imp id (fun h => (mem_filter.mp h).1))

end Main7A2.SixDensityLocal
#print axioms Main7A2.SixDensityLocal.two_two_cubic_clean_saturation
