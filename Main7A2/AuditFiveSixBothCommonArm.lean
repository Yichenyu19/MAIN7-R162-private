import Main7A2.AuditFiveSixBothCommonLock
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_six_outside_arm_missing_common (hc : SevenCritical G)
    {x y w z : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ) (hg : φ.colour g ∉ commonPresent φ) :
    G.degree z = 5 ∧ ∀ a ∈ commonPresent φ, φ.Missing z a := by
  have h := five_six_double_arm_full hc e hx hy hxw hxz hyz φ f g hf hg
  have hle := SimpleGraph.degree_le_of_le
    (common_retained_le e φ (univ \ commonPresent φ)) (v := z)
  have hz5 : G.degree z = 5 := by omega
  exact ⟨hz5,five_six_five_arm_missing_common hc e hx hy hxw hxz hyz hz5 φ f g hf hg⟩

/-- A single edge exhausts the component if its two endpoints
both miss the other colour. -/
theorem single_edge_component_separate {P : SimpleGraph V}
    (φ : ProperEdgeColouring P 7) {y s z : V}
    (f : P.Adj y s) {p : Fin 7} (hpy : φ.Missing y p) (hps : φ.Missing s p)
    (hzy : z ≠ y) (hzs : z ≠ s) :
    ¬ (φ.twoColour p (φ.colour f)).Reachable z y := by
  classical
  intro h
  have hm := NearOrbit.reachable_of_closed_slots φ p (φ.colour f) ({y,s} : Set V) (by
    intro u hu c hc
    have he : u = y ∨ u = s := by simpa using hu
    rcases he with rfl | rfl <;> rcases hc with rfl | rfl
    · exact .inl hpy
    · exact .inr ⟨s,by simp,f,rfl⟩
    · exact .inl hps
    · exact .inr ⟨y,by simp,f.symm,φ.symmetric f.symm⟩)
    (show y ∈ ({y,s} : Set V) by simp) h.symm
  have he : z = y ∨ z = s := by simpa using hm
  exact he.elim hzy hzs

/-- In the unpaid branch the same outside vacancy cannot occur
at a common six leaf and the low end of its matching-colour arm
when the outside colour is the arm's stem colour. -/
theorem unpaid_common_arm_no_shared_stem_missing (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemS)
    (hs : φ.Missing s (φ.colour f)) (hzm : φ.Missing z (φ.colour f))
    (hu : FiveUnpaid G y) : False := by
  classical
  let m := φ.colour f
  let a := φ.colour R.stemS
  have hm : φ.Missing x m := by
    by_contra h
    exact hf (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' f rfl⟩)
  have haR := unpaid_six_stem_common hc R φ hu
  have hax := (mem_filter.mp haR).2.1
  have has : ¬ φ.Missing s a := fun h => h R.stemS.symm (φ.symmetric R.stemS.symm)
  have haz : ¬ φ.Missing z a := fun h => h g.symm ((φ.symmetric g.symm).trans hcol)
  have hsz : s ≠ z := by
    intro h
    have hd := R.ds
    rw [h] at hd
    omega
  have hxy := unpaid_both_common_root_link hc R φ hu hm
  have hys : (φ.twoColour m a).Reachable y s :=
    (show (φ.twoColour m a).Adj y s from ⟨R.stemS,.inr rfl⟩).reachable
  have hyw : (φ.twoColour m a).Reachable y w :=
    (show (φ.twoColour m a).Adj y w from ⟨f,.inl rfl⟩).reachable
  have hwz : (φ.twoColour m a).Reachable w z :=
    (show (φ.twoColour m a).Adj w z from ⟨g,.inr hcol⟩).reachable
  exact φ.three_kempe_ends_separate R.sx.symm hxz hsz
    (NearOrbit.endpoint_of_missing_present φ hm hax)
    (NearOrbit.endpoint_of_missing_present φ hs has)
    (NearOrbit.endpoint_of_missing_present φ hzm haz)
    (hxy.trans hys) (hxy.trans (hyw.trans hwz))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_outside_arm_missing_common
#print axioms Main7A2.AuditSpecial.single_edge_component_separate
#print axioms Main7A2.AuditSpecial.unpaid_common_arm_no_shared_stem_missing
