import Main7A2.AuditR100FourStrongVacancies
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.FourStrongRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : FourStrongRoot G x y)
include R

theorem other_arm_of_common (hc : SevenCritical G)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {c : Fin 7}
    (hcR : c ∈ commonPresent φ) (v : V) :
    ∃ w z, w ≠ v ∧ G.Adj y w ∧ w ≠ x ∧ z ≠ x ∧ z ≠ y ∧ G.degree z ≤ 4 ∧
      ∃ g : (FanRoot G x y).Adj w z, φ.colour g = c := by
  obtain ⟨a,b,z,t,hab,ea,hax,eb,hbx,hzx,hzy,htx,hty,hz,ht,g,l,hg,hl⟩ :=
    R.two_arms_of_common hc φ hcR
  by_cases h : a = v
  · exact ⟨b,t,fun he => hab (h.trans he.symm),eb,hbx,htx,hty,ht,l,hl⟩
  · exact ⟨a,z,h,ea,hax,hzx,hzy,hz,g,hg⟩

/-- Any two distinct full supports in the four-strong root have
different low ends, even if their arm colours differ. -/
theorem distinct_ends (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w v z : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v z) : False := by
  classical
  let c := φ.colour g
  let d := φ.colour l
  have hcR := R.arm_common hc φ w ew hwx z hzx hzy hz g
  have hdR := R.arm_common hc φ v ev hvx z hzx hzy hz l
  have hcd : c ≠ d := by
    intro he
    exact φ.proper g.symm l.symm hwv
      ((φ.symmetric g.symm).trans (he.trans (φ.symmetric l.symm).symm))
  obtain ⟨a,t,hav,ea,hax,htx,hty,ht,j,hj⟩ := R.other_arm_of_common hc φ hdR v
  have hzt : z ≠ t := by
    intro he
    subst t
    exact φ.proper j.symm l.symm hav
      ((φ.symmetric j.symm).trans (hj.trans (φ.symmetric l.symm).symm))
  obtain ⟨_,_,hU⟩ := R.same_colour_quartics hc φ ev ea hvx hax hav.symm hzx hzy htx hty hz ht l j hj.symm
  have htc : φ.Missing t c := by
    have hm : c ∈ φ.retainedMissing univ z ∪ φ.retainedMissing univ t := by
      rw [hU]
      exact mem_erase.mpr ⟨hcd,mem_univ _⟩
    rcases mem_union.mp hm with h | h
    · exact False.elim ((mem_filter.mp h).2 g.symm (φ.symmetric g.symm))
    · exact (mem_filter.mp h).2
  have hcZ : ¬ φ.Missing z c := fun h => h g.symm (φ.symmetric g.symm)
  have hdZ : ¬ φ.Missing z d := fun h => h l.symm (φ.symmetric l.symm)
  have hZcnt := φ.degree_add_fanMissing R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hZcnt
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ z).card by omega)
  have hmz := (mem_filter.mp hm).2
  have hmc : m ≠ c := fun h => hcZ (h ▸ hmz)
  have hmd : m ≠ d := fun h => hdZ (h ▸ hmz)
  have hpair : commonPresent φ = {c,d} := by
    have hc' := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hc'
    symm
    apply eq_of_subset_of_card_le
    · intro e he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl
      · exact hcR
      · exact hdR
    · rw [card_pair hcd]
      omega
  have hmout : m ∉ commonPresent φ := by rw [hpair]; simp [hmc,hmd]
  have hr : φ.Missing x m ∨ φ.Missing y m := by
    by_contra hn
    push Not at hn
    exact hmout (mem_filter.mpr ⟨mem_univ _,hn.1,hn.2⟩)
  obtain ⟨r,hrr,hrm⟩ : ∃ r, (r = x ∨ r = y) ∧ φ.Missing r m := by
    rcases hr with h | h
    · exact ⟨x,.inl rfl,h⟩
    · exact ⟨y,.inr rfl,h⟩
  have hrc : ¬ φ.Missing r c := by
    rcases hrr with rfl | rfl
    · exact (mem_filter.mp hcR).2.1
    · exact (mem_filter.mp hcR).2.2
  have hzr : z ≠ r := by rcases hrr with rfl | rfl <;> assumption
  have htr : t ≠ r := by rcases hrr with rfl | rfl <;> assumption
  have hlz := R.arm_lock hc φ ew hwx hzx hzy hz g hrr hrm
  have hnot : ¬ (φ.twoColour m c).Reachable r t := by
    intro h
    by_cases htm : φ.Missing t m
    · exact htr (NearOrbit.isolated_of_two_missing φ htm htc h.symm).symm
    · exact φ.three_kempe_ends_separate hzr.symm htr.symm hzt
        (NearOrbit.endpoint_of_missing_present φ hrm hrc)
        (NearOrbit.endpoint_of_missing_present φ hmz hcZ)
        (NearOrbit.endpoint_of_present_missing φ htm htc) hlz.symm h
  let ψ := φ.kempeSwap m c r
  have hr' : ψ.Missing r c :=
    (φ.missing_kempeSwap m c c r r SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hrm)
  have hz' : ψ.Missing z c :=
    (φ.missing_kempeSwap m c c r z hlz.symm).2
      (by rw [Equiv.swap_apply_right]; exact hmz)
  have ht' := (φ.missing_kempeSwap_of_not_reachable m c c r t hnot).2 htc
  have hl' : ψ.colour l = d := R.fixed_colour_swap φ r l hmd.symm hcd.symm
  have hj' : ψ.colour j = d := by
    have hjm : φ.colour j ≠ m := by rw [hj]; exact hmd.symm
    have hjc : φ.colour j ≠ c := by rw [hj]; exact hcd.symm
    rw [R.fixed_colour_swap φ r j hjm hjc,hj]
  exact R.no_shared_outside hc ψ ev ea hvx hax hav.symm hzx hzy htx hty hz ht l j
    (hl'.trans hj'.symm) hrr hr' hz' ht'

/-- Graph-level exclusion of repeated strong endpoints. -/
theorem graph_distinct_ends (hc : SevenCritical G)
    {w v z : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (hz : G.degree z ≤ 4)
    (e1 : G.Adj w z) (e2 : G.Adj v z) : False := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour R.edge
  exact R.distinct_ends hc φ ew ev hwx hvx hwv hzx hzy hz
    (fanRoot_adj_of_ne e1 hwx ew.ne.symm)
    (fanRoot_adj_of_ne e2 hvx ev.ne.symm)

end Main7A2.AuditSpecial.FourStrongRoot
#print axioms Main7A2.AuditSpecial.FourStrongRoot.other_arm_of_common
#print axioms Main7A2.AuditSpecial.FourStrongRoot.distinct_ends
#print axioms Main7A2.AuditSpecial.FourStrongRoot.graph_distinct_ends
