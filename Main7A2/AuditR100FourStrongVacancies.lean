import Main7A2.AuditR100FourStrongBudget
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.FourStrongRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : FourStrongRoot G x y)
include R

theorem fixed_colour_swap (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {a b : Fin 7} (r : V) {v w : V} (g : (FanRoot G x y).Adj v w)
    (ha : φ.colour g ≠ a) (hb : φ.colour g ≠ b) :
    (φ.kempeSwap a b r).colour g = φ.colour g := by
  by_cases h : (φ.twoColour a b).Reachable r v
  · rw [φ.kempeSwap_colour_of_reachable _ _ g h,Equiv.swap_apply_of_ne_of_ne ha hb]
  · exact φ.kempeSwap_colour_of_not_reachable _ _ g h

omit R in
theorem present_fixed_swap (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {a b c : Fin 7} (r v : V) (hca : c ≠ a) (hcb : c ≠ b)
    (hp : ¬ φ.Missing v c) : ¬ (φ.kempeSwap a b r).Missing v c := by
  intro hm
  apply hp
  by_cases h : (φ.twoColour a b).Reachable r v
  · have hh := (φ.missing_kempeSwap a b c r v h).1 hm
    rwa [Equiv.swap_apply_of_ne_of_ne hca hcb] at hh
  · exact (φ.missing_kempeSwap_of_not_reachable _ _ _ _ _ h).1 hm

/-- The remaining common-colour vacancy is also disjoint on two
same-colour arms. A root exchange would force all five outside
colours to be present at a fixed opposite-colour low endpoint. -/
theorem no_shared_common (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w v z t : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v t)
    (he : φ.colour g = φ.colour l) {d : Fin 7}
    (hd : d ∈ commonPresent φ) (hzd : φ.Missing z d) (htd : φ.Missing t d) : False := by
  classical
  let c := φ.colour g
  have hcR := R.arm_common hc φ w ew hwx z hzx hzy hz g
  have hcd : c ≠ d := fun h => hzd g.symm ((φ.symmetric g.symm).trans h)
  obtain ⟨a,b,u,q,_,ea,hax,_,_,hux,huy,_,_,hu,_,j,_,hj,_⟩ := R.two_arms_of_common hc φ hd
  have huz : u ≠ z := by
    intro h
    subst u
    exact hzd j.symm ((φ.symmetric j.symm).trans hj)
  have hut : u ≠ t := by
    intro h
    subst u
    exact htd j.symm ((φ.symmetric j.symm).trans hj)
  have hud : ¬ φ.Missing u d := fun h => h j.symm ((φ.symmetric j.symm).trans hj)
  have hmiss (m : Fin 7) (hm : φ.Missing u m) : m = c := by
    by_contra hn
    have hmd : m ≠ d := fun h => hud (h ▸ hm)
    have hR2 := commonPresent_card hc R.edge φ
    rw [R.dx,R.dy] at hR2
    have hpair : commonPresent φ = {c,d} := by
      symm
      apply eq_of_subset_of_card_le
      · intro a ha
        simp only [mem_insert,mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hcR
        · exact hd
      · rw [card_pair hcd]
        omega
    have hmo : m ∉ commonPresent φ := by rw [hpair]; simp [hn,hmd]
    have hr : φ.Missing x m ∨ φ.Missing y m := by
      by_contra hh
      push Not at hh
      exact hmo (mem_filter.mpr ⟨mem_univ _,hh.1,hh.2⟩)
    obtain ⟨r,hrr,hrm⟩ : ∃ r, (r = x ∨ r = y) ∧ φ.Missing r m := by
      rcases hr with hh | hh
      · exact ⟨x,.inl rfl,hh⟩
      · exact ⟨y,.inr rfl,hh⟩
    let ψ := φ.kempeSwap m d r
    have hrd : ¬ φ.Missing r d := by
      rcases hrr with h | h
      · exact h ▸ (mem_filter.mp hd).2.1
      · exact h ▸ (mem_filter.mp hd).2.2
    have hrD : ψ.Missing r d :=
      (φ.missing_kempeSwap m d d r r SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_right]; exact hrm)
    have hdo : d ∉ commonPresent ψ := by
      intro hh
      rcases hrr with rfl | rfl
      · exact (mem_filter.mp hh).2.1 hrD
      · exact (mem_filter.mp hh).2.2 hrD
    have hg' : ψ.colour g = c := fixed_colour_swap R φ r g (Ne.symm hn) hcd
    have hl' : ψ.colour l = c := by
      have h1 : φ.colour l ≠ m := by rw [← he]; exact Ne.symm hn
      have h2 : φ.colour l ≠ d := by rw [← he]; exact hcd
      rw [fixed_colour_swap R φ r l h1 h2,← he]
    have hreach : (φ.twoColour m d).Reachable r z ∨ (φ.twoColour m d).Reachable r t := by
      by_contra hh
      push Not at hh
      have hz' := (φ.missing_kempeSwap_of_not_reachable m d d r z hh.1).2 hzd
      have ht' := (φ.missing_kempeSwap_of_not_reachable m d d r t hh.2).2 htd
      exact R.no_shared_outside hc ψ ew ev hwx hvx hwv hzx hzy htx hty hz ht g l
        (hg'.trans hl'.symm) hrr hrD hz' ht'
    have hru : (φ.twoColour m d).Reachable r u := by
      by_contra h
      have hju := φ.kempeSwap_colour_of_not_reachable m d j.symm h
      have hJ : ψ.colour j = d := by
        rw [← ψ.symmetric j.symm,hju,φ.symmetric j.symm,hj]
      exact hdo (hJ ▸ R.arm_common hc ψ a ea hax u hux huy hu j)
    have hur : u ≠ r := by rcases hrr with rfl | rfl <;> assumption
    rcases hreach with h | h
    · have hzr : z ≠ r := by rcases hrr with rfl | rfl <;> assumption
      have hzm : ¬ φ.Missing z m := fun hh =>
        hzr (NearOrbit.isolated_of_two_missing φ hh hzd h.symm).symm
      exact φ.three_kempe_ends_separate hur.symm hzr.symm huz
        (NearOrbit.endpoint_of_missing_present φ hrm hrd)
        (NearOrbit.endpoint_of_missing_present φ hm hud)
        (NearOrbit.endpoint_of_present_missing φ hzm hzd) hru h
    · have htr : t ≠ r := by rcases hrr with rfl | rfl <;> assumption
      have htm : ¬ φ.Missing t m := fun hh =>
        htr (NearOrbit.isolated_of_two_missing φ hh htd h.symm).symm
      exact φ.three_kempe_ends_separate hur.symm htr.symm hut
        (NearOrbit.endpoint_of_missing_present φ hrm hrd)
        (NearOrbit.endpoint_of_missing_present φ hm hud)
        (NearOrbit.endpoint_of_present_missing φ htm htd) hru h
  have hsub : φ.retainedMissing univ u ⊆ {c} := by
    intro m hm
    exact mem_singleton.mpr (hmiss m (mem_filter.mp hm).2)
  have hcnt := φ.degree_add_fanMissing R.edge u
  simp only [hux,huy,or_self,ite_false,Nat.add_zero] at hcnt
  have hle := card_le_card hsub
  rw [card_singleton] at hle
  omega

theorem same_colour_missing_disjoint (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w v z t : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v t)
    (he : φ.colour g = φ.colour l) :
    Disjoint (φ.retainedMissing univ z) (φ.retainedMissing univ t) := by
  classical
  apply disjoint_left.mpr
  intro m hm hn
  have hmz := (mem_filter.mp hm).2
  have hmt := (mem_filter.mp hn).2
  by_cases hx : φ.Missing x m
  · exact R.no_shared_outside hc φ ew ev hwx hvx hwv hzx hzy htx hty hz ht g l he (.inl rfl) hx hmz hmt
  by_cases hy : φ.Missing y m
  · exact R.no_shared_outside hc φ ew ev hwx hvx hwv hzx hzy htx hty hz ht g l he (.inr rfl) hy hmz hmt
  exact R.no_shared_common hc φ ew ev hwx hvx hwv hzx hzy htx hty hz ht g l he
    (mem_filter.mpr ⟨mem_univ _,hx,hy⟩) hmz hmt

theorem same_colour_quartics (hc : SevenCritical G) (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {w v z t : V} (ew : G.Adj y w) (ev : G.Adj y v) (hwx : w ≠ x) (hvx : v ≠ x)
    (hwv : w ≠ v) (hzx : z ≠ x) (hzy : z ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (hz : G.degree z ≤ 4) (ht : G.degree t ≤ 4)
    (g : (FanRoot G x y).Adj w z) (l : (FanRoot G x y).Adj v t)
    (he : φ.colour g = φ.colour l) :
    G.degree z = 4 ∧ G.degree t = 4 ∧
      φ.retainedMissing univ z ∪ φ.retainedMissing univ t = univ.erase (φ.colour g) := by
  classical
  let A := φ.retainedMissing univ z
  let B := φ.retainedMissing univ t
  have hd := R.same_colour_missing_disjoint hc φ ew ev hwx hvx hwv hzx hzy htx hty hz ht g l he
  have hsub : A ∪ B ⊆ (univ : Finset (Fin 7)).erase (φ.colour g) := by
    intro m hm
    apply mem_erase.mpr
    refine ⟨?_,mem_univ _⟩
    intro h
    subst m
    rcases mem_union.mp hm with ha | hb
    · exact (mem_filter.mp ha).2 g.symm (φ.symmetric g.symm)
    · exact (mem_filter.mp hb).2 l.symm ((φ.symmetric l.symm).trans he.symm)
  have h1 := φ.degree_add_fanMissing R.edge z
  have h2 := φ.degree_add_fanMissing R.edge t
  simp only [hzx,hzy,htx,hty,or_self,ite_false,Nat.add_zero] at h1 h2
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd] at hle
  have h6 : ((univ : Finset (Fin 7)).erase (φ.colour g)).card = 6 := by simp
  change G.degree z + A.card = 7 at h1
  change G.degree t + B.card = 7 at h2
  change A.card + B.card ≤ _ at hle
  refine ⟨by omega,by omega,?_⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_union_of_disjoint hd,h6]
  change 6 ≤ A.card + B.card
  omega

end Main7A2.AuditSpecial.FourStrongRoot
#print axioms Main7A2.AuditSpecial.FourStrongRoot.no_shared_common
#print axioms Main7A2.AuditSpecial.FourStrongRoot.same_colour_missing_disjoint
#print axioms Main7A2.AuditSpecial.FourStrongRoot.same_colour_quartics
