import Main7A2.R68CNearSevenPivotPreparation
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.NearSeven
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y : V} (R : Root G x y)
include R

/-- Two distinct strong-arm endpoints cannot share a centre vacancy
when their stems are noncommon. -/
theorem two_arm_no_shared_centre (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (htt0 : t ≠ t0) (ht0 : G.degree t0 ≤ 5) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma)
    {m : Fin 7} (hmy : T.col.Missing y m) (hm0 : T.col.Missing t0 m)
    (hmt : T.col.Missing t m) : False := by
  have hg0 := strong_arm R hG T hz0x ht0x ht0y ht0 f0 g0 hf0
  have hg := strong_arm R hG T hzx htx hty ht f g hf
  have hp0 : ¬ T.col.Missing t0 T.gamma := fun h => h g0.symm ((T.col.symmetric g0.symm).trans hg0)
  have hp : ¬ T.col.Missing t T.gamma := fun h => h g.symm ((T.col.symmetric g.symm).trans hg)
  have hl0 := strong_arm_centre_link R hG T hz0x ht0x ht0y ht0 f0 g0 hf0 hmy hm0
  have hl := strong_arm_centre_link R hG T hzx htx hty ht f g hf hmy hmt
  exact T.col.three_kempe_ends_separate ht0y.symm hty.symm htt0.symm
    (endpoint_of_present_missing T.col T.py hmy)
    (endpoint_of_present_missing T.col hp0 hm0)
    (endpoint_of_present_missing T.col hp hmt) hl0.symm hl.symm

/-- Prepare the pivot endpoint with its stem vacancy and prepare
the other endpoint with a different centre vacancy, simultaneously. -/
theorem prepare_two_arms (hG : ¬ HasKColouring G 7) (T : Table G x y)
    {z0 z t0 t : V} (hz0x : z0 ≠ x) (hzx : z ≠ x)
    (ht0x : t0 ≠ x) (ht0y : t0 ≠ y) (htx : t ≠ x) (hty : t ≠ y)
    (htt0 : t ≠ t0) (ht0 : G.degree t0 ≤ 5) (ht : G.degree t ≤ 5)
    (f0 : (FanRoot G x y).Adj y z0) (g0 : (FanRoot G x y).Adj z0 t0)
    (f : (FanRoot G x y).Adj y z) (g : (FanRoot G x y).Adj z t)
    (hf0 : T.col.colour f0 ≠ T.gamma) (hf : T.col.colour f ≠ T.gamma) :
    ∃ (U : Table G x y) (m0 m : Fin 7), Protected T U ∧
      U.col.Missing t0 (U.col.colour f0) ∧ U.col.Missing y m0 ∧
      U.col.Missing t0 m0 ∧ U.col.Missing y m ∧ U.col.Missing t m ∧ m ≠ m0 := by
  classical
  let a := T.col.colour f0
  have ha : T.col.Missing x a := (palette R hG T hf0).resolve_right (fun h => h f0 rfl)
  have hg0 := strong_arm R hG T hz0x ht0x ht0y ht0 f0 g0 hf0
  obtain ⟨S,m0,hS,ha0,hm0y,hm00⟩ :=
    prepare_pivot R hG T ht0x ht0y ht0 ha (fun h => h g0.symm ((T.col.symmetric g0.symm).trans hg0))
  have hf0S : S.col.colour f0 ≠ S.gamma := by rw [hS.2.2.2.1 f0,hS.1]; exact hf0
  have hfS : S.col.colour f ≠ S.gamma := by rw [hS.2.2.2.1 f,hS.1]; exact hf
  have hgS := strong_arm R hG S hzx htx hty ht f g hfS
  by_cases hex : ∃ m, S.col.Missing y m ∧ S.col.Missing t m
  · obtain ⟨m,hmy,hmt⟩ := hex
    have hne : m ≠ m0 := by
      intro he
      subst m
      exact two_arm_no_shared_centre R hG S hz0x hzx ht0x ht0y htx hty
        htt0 ht0 ht f0 g0 f g hf0S hfS hm0y hm00 hmt
    exact ⟨S,m0,m,hS,(hS.2.2.2.1 f0).symm ▸ ha0,hm0y,hm00,hmy,hmt,hne⟩
  have hcnt := S.col.degree_add_fanMissing R.edge t
  simp only [htx,hty,or_self,ite_false,Nat.add_zero] at hcnt
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < (S.col.retainedMissing univ t).card by simp; omega)
  have hdt := (mem_filter.mp hd).2
  have hda : d ≠ a := fun h => hdn (by simp [h])
  have hdg : d ≠ S.gamma := fun h =>
    hdt g.symm ((S.col.symmetric g.symm).trans (hgS.trans h.symm))
  have hdx : S.col.Missing x d :=
    (palette R hG S hdg).resolve_right (fun h => hex ⟨d,h,hdt⟩)
  have hcy := S.col.degree_add_fanMissing R.edge y
  simp [R.dy] at hcy
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({m0}:Finset (Fin 7)).card < (S.col.retainedMissing univ y).card by simp; omega)
  have hmy := (mem_filter.mp hm).2
  have hmm0 : m ≠ m0 := fun h => hmn (by simp [h])
  have hax := (hS.2.1 a).2 ha
  have ham : a ≠ m := fun h => hG ⟨S.col.restoreEdge a hax (h.symm ▸ hmy)⟩
  have hm0d : m0 ≠ d := fun h => hG ⟨S.col.restoreEdge d hdx (h ▸ hm0y)⟩
  obtain ⟨ψ,hx,hy,hstar,hkeep,hmiss,_,hmt⟩ :=
    r46c_generic_exterior_swap hG R.edge htx hty S.col hdx hmy (.inl hdt)
  have hmg : m ≠ S.gamma := fun h => S.py (h ▸ hmy)
  let U : Table G x y := ⟨ψ,S.gamma,fun h => S.px ((hx _).1 h),fun h => S.py ((hy _).1 h)⟩
  have hU : Protected S U := ⟨rfl,hx,hy,hstar,
    fun f hf => (hkeep f (hf.trans_ne hdg.symm) (hf.trans_ne hmg.symm)).trans hf,
    fun v h => hmiss hdg.symm hmg.symm h⟩
  have haU : U.col.Missing t0 a := hmiss hda.symm ham ha0
  have h0U : U.col.Missing t0 m0 := hmiss hm0d hmm0.symm hm00
  have hfa : U.col.colour f0 = a := (hstar f0).trans (hS.2.2.2.1 f0)
  exact ⟨U,m0,m,protected_trans hS hU,hfa.symm ▸ haU,
    (hy _).2 hm0y,h0U,(hy _).2 hmy,hmt.2 hdt,hmm0⟩

end Main7A2.AuditSpecial.NearSeven
#print axioms Main7A2.AuditSpecial.NearSeven.two_arm_no_shared_centre
#print axioms Main7A2.AuditSpecial.NearSeven.prepare_two_arms
