import Main7A2.AuditFiveSixProtectedFan

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t}

namespace TwoSixTable

/-- The exterior endpoint has a missing colour in the five-side
missing palette after at most one protected exchange. A specified
actual incident edge and the root star retain their colours. -/
theorem prepare_vacancy (T : TwoSixTable R) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (g : (FanRoot G x y).Adj z w) :
    ∃ U : TwoSixTable R, ∃ a : Fin 7, U.col.Missing y a ∧ U.col.Missing z a ∧
      U.col.colour g = T.col.colour g ∧
      (∀ c, U.col.Missing y c ↔ T.col.Missing y c) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  by_cases h : ∃ a : Fin 7, T.col.Missing y a ∧ T.col.Missing z a
  · obtain ⟨a,hay,haz⟩ := h
    exact ⟨T,a,hay,haz,rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩
  have hcount := T.col.degree_add_fanMissing R.edge z
  simp only [hzx,hzy,or_self,ite_false,Nat.add_zero] at hcount
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ z).card by omega)
  have hbz := (mem_filter.mp hb).2
  have hby : ¬ T.col.Missing y b := fun hh => h ⟨b,hh,hbz⟩
  have hycount := T.col.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨a,ha,han⟩ := exists_mem_notMem_of_card_lt_card
    (show ({T.col.colour g} : Finset (Fin 7)).card <
      (T.col.retainedMissing univ y).card by simp; omega)
  have hay := (mem_filter.mp ha).2
  have haz : ¬ T.col.Missing z a := fun hh => h ⟨a,hay,hh⟩
  have hga : T.col.colour g ≠ a := fun he => han (by simp [he])
  have hgb : T.col.colour g ≠ b := hbz g
  obtain ⟨U,hu,hy',hstar⟩ := T.exterior_swap hc hay hby hzx hzy hzs hzt
    (.inr ⟨hbz,haz⟩)
  have hnew : U.col.Missing z a := by
    rw [hu]
    exact (T.col.missing_kempeSwap a b a z z SimpleGraph.Reachable.rfl).2 (by
      rw [Equiv.swap_apply_left]; exact hbz)
  have hcol : U.col.colour g = T.col.colour g := by
    rw [hu,T.col.kempeSwap_colour_of_reachable a b g SimpleGraph.Reachable.rfl,
      Equiv.swap_apply_of_ne_of_ne hga hgb]
  exact ⟨U,a,(hy' a).2 hay,hnew,hcol,hy',hstar⟩

/-- The leg can be moved to a colour missing at the five-side,
without changing its real root star. -/
theorem normalize_leg (T : TwoSixTable R) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5) (g : (FanRoot G x y).Adj z w) :
    ∃ U : TwoSixTable R, U.col.Missing y (U.col.colour g) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  by_cases h : T.col.Missing y (T.col.colour g)
  · exact ⟨T,h,fun _ _ => rfl⟩
  obtain ⟨U,a,hay,haz,hcol,hy',hstar⟩ := T.prepare_vacancy hc hzx hzy hzs hzt hz g
  let b := U.col.colour g
  have hb : ¬ U.col.Missing y b := by
    change ¬ U.col.Missing y (U.col.colour g)
    rw [hcol,hy']
    exact h
  have hbz : ¬ U.col.Missing z b := fun hh => hh g rfl
  obtain ⟨W,hw,hy'',hstar'⟩ := U.exterior_swap hc hay hb hzx hzy hzs hzt
    (.inl ⟨haz,hbz⟩)
  have hleg : W.col.colour g = a := by
    rw [hw,U.col.kempeSwap_colour_of_reachable a b g SimpleGraph.Reachable.rfl]
    change Equiv.swap a b b = a
    exact Equiv.swap_apply_right a b
  exact ⟨W,by rw [hleg,hy'']; exact hay,fun v ed => (hstar' v ed).trans (hstar v ed)⟩

/-- With both six-stems retained, there is no exterior low arm
from a fourth neighbour. This is a whole branch, not just a
bound on a particular colour table. -/
theorem no_remote_low (T : TwoSixTable R) (hc : SevenCritical G)
    {z w : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s) (hzt : z ≠ t)
    (hz : G.degree z ≤ 5)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w) : False := by
  classical
  obtain ⟨U,hleg,_⟩ := T.normalize_leg hc hzx hzy hzs hzt hz g
  obtain ⟨W,a,hay,haz,hcol,hy',hstar⟩ := U.prepare_vacancy hc hzx hzy hzs hzt hz g
  let b := W.col.colour f
  let d := W.col.colour g
  have hdy : W.col.Missing y d := by
    change W.col.Missing y (W.col.colour g)
    rw [hcol,hy']
    exact hleg
  have hb : ¬ W.col.Missing y b := fun h => h f rfl
  have hda : d ≠ a := haz g
  have hdb : d ≠ b := by
    intro h
    exact hb (h ▸ hdy)
  have hdz : ¬ W.col.Missing z d := fun h => h g rfl
  have impossible (P : TwoSixTable R) (hbz : P.col.Missing z b)
      (hdy : P.col.Missing y d)
      (hf : P.col.colour f = b) (hg : P.col.colour g = d) : False := by
    have hb' : ¬ P.col.Missing y b := fun h => h f hf
    have hd' : ¬ P.col.Missing z d := fun h => h g hg
    have hsep := P.cross_separated hc hdy hb' hzx hzy hzs hzt (.inr ⟨hbz,hd'⟩)
    have e1 : (P.col.twoColour d b).Adj z w := ⟨g,.inl hg⟩
    have e2 : (P.col.twoColour d b).Adj y w := ⟨f,.inr hf⟩
    exact hsep (e1.reachable.trans e2.reachable.symm)
  by_cases hbz : W.col.Missing z b
  · exact impossible W hbz hdy rfl rfl
  · obtain ⟨P,hp,hy'',hstar'⟩ := W.exterior_swap hc hay hb hzx hzy hzs hzt
      (.inl ⟨haz,hbz⟩)
    have hzB : P.col.Missing z b := by
      rw [hp]
      exact (W.col.missing_kempeSwap a b b z z SimpleGraph.Reachable.rfl).2 (by
        rw [Equiv.swap_apply_right]; exact haz)
    have hg' : P.col.colour g = d := by
      rw [hp,W.col.kempeSwap_colour_of_reachable a b g SimpleGraph.Reachable.rfl]
      exact Equiv.swap_apply_of_ne_of_ne hda hdb
    exact impossible P hzB ((hy'' d).2 hdy) (hstar' w f) hg'

/-- Actual seven-supports in this fan branch have no other
five-or-lower neighbour. -/
theorem support_private (T : TwoSixTable R) (hc : SevenCritical G)
    {w : V} (f : (FanRoot G x y).Adj y w) (hw : G.degree w = 7) :
    lowHits G w = {y} := by
  classical
  ext z
  rw [mem_singleton]
  constructor
  · intro hz
    obtain ⟨ewz,hz5⟩ := (mem_lowHits G w z).1 hz
    by_contra hzy
    have hzx : z ≠ x := by intro h; rw [h,R.dx] at hz5; omega
    have hzs : z ≠ s := by intro h; rw [h,R.ds] at hz5; omega
    have hzt : z ≠ t := by intro h; rw [h,R.dt] at hz5; omega
    have g := fanRoot_adj_of_ne ewz.symm hzx hzy
    exact T.no_remote_low hc hzx hzy hzs hzt hz5 f g
  · intro h
    subst z
    exact (mem_lowHits G w y).2 ⟨(fanRoot_adj_iff.mp f).1.symm,by rw [R.dy]⟩

end TwoSixTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.TwoSixTable.prepare_vacancy
#print axioms Main7A2.AuditSpecial.TwoSixTable.normalize_leg
#print axioms Main7A2.AuditSpecial.TwoSixTable.no_remote_low
#print axioms Main7A2.AuditSpecial.TwoSixTable.support_private
