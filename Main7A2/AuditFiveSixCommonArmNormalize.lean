import Main7A2.AuditFiveSixCommonArmTable
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t} {a : Fin 7}

namespace CommonArmTable

/-- Prepare one vacancy from the five-root missing palette at a
remote low vertex, preserving any specified actual incident edge. -/
theorem prepare_vacancy (T : CommonArmTable R a) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5) (g : (FanRoot G x y).Adj z w) :
    ∃ U : CommonArmTable R a, ∃ p : Fin 7,
      U.col.Missing y p ∧ U.col.Missing z p ∧
      U.col.colour g = T.col.colour g ∧
      commonPresent U.col = commonPresent T.col ∧
      (∀ c, U.col.Missing y c ↔ T.col.Missing y c) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  by_cases h : ∃ p : Fin 7, T.col.Missing y p ∧ T.col.Missing z p
  · obtain ⟨p,hp,hz⟩ := h
    exact ⟨T,p,hp,hz,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩
  let b := T.col.colour R.stemT
  have hzcount := T.col.degree_add_fanMissing R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hzcount
  obtain ⟨q,hq,hqn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b} : Finset (Fin 7)).card < (T.col.retainedMissing univ z).card by simp; omega)
  have hqz := (mem_filter.mp hq).2
  have hqb : q ≠ b := fun he => hqn (by simp [he])
  have hqy : ¬ T.col.Missing y q := fun hh => h ⟨q,hh,hqz⟩
  have hqA : T.col.Missing x q ∨ q = a := by
    by_cases hqx : T.col.Missing x q
    · exact .inl hqx
    · right
      have hm : q ∈ commonPresent T.col := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
      rw [T.palette hc] at hm
      simp only [mem_insert,mem_singleton] at hm
      exact hm.resolve_right hqb
  have hycount := T.col.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp,hpn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.col.colour g} : Finset (Fin 7)).card <
      (T.col.retainedMissing univ y).card by simp; omega)
  have hpy := (mem_filter.mp hp).2
  have hpz : ¬ T.col.Missing z p := fun hh => h ⟨p,hpy,hh⟩
  have hgp : T.col.colour g ≠ p := fun he => hpn (by simp [he])
  have hgq : T.col.colour g ≠ q := hqz g
  obtain ⟨U,hu,hR,hy',hstar⟩ := T.protected_swap hc hzx hzy hzs hpy hqA
    (.inr ⟨hqz,hpz⟩)
  have hpz' : U.col.Missing z p := by
    rw [hu]
    exact (T.col.missing_kempeSwap p q p z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hqz)
  have hg' : U.col.colour g = T.col.colour g := by
    rw [hu,T.col.kempeSwap_colour_of_reachable p q g SimpleGraph.Reachable.rfl]
    exact Equiv.swap_apply_of_ne_of_ne hgp hgq
  exact ⟨U,p,(hy' p).2 hpy,hpz',hg',hR,hy',hstar⟩

/-- Every leg already outside the common palette can be moved
into the five-root missing palette, preserving the five-root star. -/
theorem normalize_outside_leg (T : CommonArmTable R a) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5) (g : (FanRoot G x y).Adj z w)
    (hg : T.col.colour g ∉ commonPresent T.col) :
    ∃ U : CommonArmTable R a,
      U.col.Missing y (U.col.colour g) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  by_cases h : T.col.Missing y (T.col.colour g)
  · exact ⟨T,h,fun _ _ => rfl⟩
  obtain ⟨U,p,hpy,hpz,hg',hR,hy',hstar⟩ :=
    T.prepare_vacancy hc hzx hzy hzs hz g
  let d := U.col.colour g
  have hdout : d ∉ commonPresent U.col := by
    change U.col.colour g ∉ commonPresent U.col
    rw [hg',hR]
    exact hg
  have hdy : ¬ U.col.Missing y d := by
    change ¬ U.col.Missing y (U.col.colour g)
    rw [hg',hy']
    exact h
  have hdx : U.col.Missing x d := by
    by_contra hn
    exact hdout (mem_filter.mpr ⟨mem_univ _,hn,hdy⟩)
  have hdz : ¬ U.col.Missing z d := fun hh => hh g rfl
  obtain ⟨W,hw,_,hy'',hstar'⟩ := U.protected_swap hc hzx hzy hzs hpy
    (.inl hdx) (.inl ⟨hpz,hdz⟩)
  have hleg : W.col.colour g = p := by
    rw [hw,U.col.kempeSwap_colour_of_reachable p d g SimpleGraph.Reachable.rfl]
    change Equiv.swap p d d = p
    exact Equiv.swap_apply_right p d
  exact ⟨W,by rw [hleg,hy'']; exact hpy,fun v ed => (hstar' v ed).trans (hstar v ed)⟩

/-- A leg colour missing at the five root can be protected while
creating the missing common colour at its exterior endpoint. -/
theorem prepare_common_vacancy (T : CommonArmTable R a) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5) (g : (FanRoot G x y).Adj z w)
    (hg : T.col.Missing y (T.col.colour g)) :
    ∃ U : CommonArmTable R a, U.col.Missing z a ∧
      U.col.Missing y (U.col.colour g) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  obtain ⟨U,p,hpy,hpz,hg',_,hy',hstar⟩ := T.prepare_vacancy hc hzx hzy hzs hz g
  have hgy : U.col.Missing y (U.col.colour g) := by rw [hg',hy']; exact hg
  by_cases hza : U.col.Missing z a
  · exact ⟨U,hza,hgy,hstar⟩
  have hgp : U.col.colour g ≠ p := hpz g
  have hga : U.col.colour g ≠ a := by
    intro he
    rw [he] at hgy
    exact (mem_filter.mp U.commonA).2.2 hgy
  obtain ⟨W,hw,_,hy'',hstar'⟩ := U.protected_swap hc hzx hzy hzs hpy
    (.inr rfl) (.inl ⟨hpz,hza⟩)
  have hza' : W.col.Missing z a := by
    rw [hw]
    exact (U.col.missing_kempeSwap p a a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hpz)
  have hleg : W.col.colour g = U.col.colour g := by
    rw [hw,U.col.kempeSwap_colour_of_reachable p a g SimpleGraph.Reachable.rfl]
    exact Equiv.swap_apply_of_ne_of_ne hgp hga
  exact ⟨W,hza',by rw [hleg,hy'']; exact hgy,fun v ed => (hstar' v ed).trans (hstar v ed)⟩

end CommonArmTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CommonArmTable.prepare_vacancy
#print axioms Main7A2.AuditSpecial.CommonArmTable.normalize_outside_leg
#print axioms Main7A2.AuditSpecial.CommonArmTable.prepare_common_vacancy
