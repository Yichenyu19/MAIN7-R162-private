import Main7A2.AuditFiveSixCommonArmLeg
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t} {a : Fin 7}

namespace CommonArmTable

/-- The remote common arm forces every five-root missing colour
to be present at the common six leaf. -/
theorem common_stem_leaf_present (T : CommonArmTable R a) (hc : SevenCritical G)
    {w z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hf : T.col.colour f = a) {p : Fin 7} (hp : T.col.Missing y p) :
    ¬ T.col.Missing t p := by
  classical
  let b := T.col.colour R.stemT
  have hg := T.common_stem_leg hc hzx hzy hzs hz f g hf
  have hpout : p ∉ commonPresent T.col := fun h => (mem_filter.mp h).2.2 hp
  have hpa : p ≠ a := fun h => hpout (h.symm ▸ T.commonA)
  have hpb : p ≠ b := by
    intro h
    exact hpout (h.symm ▸ T.commonT)
  intro hpt
  have hsep : ¬ (T.col.twoColour p b).Reachable z y := by
    intro h
    have hmem := NearOrbit.reachable_of_closed_slots T.col p b ({y,t} : Set V) (by
      intro u hu c h'
      have he : u = y ∨ u = t := by simpa using hu
      rcases he with rfl | rfl <;> rcases h' with rfl | rfl
      · exact .inl hp
      · exact .inr ⟨t,by simp,R.stemT,rfl⟩
      · exact .inl hpt
      · exact .inr ⟨y,by simp,R.stemT.symm,T.col.symmetric R.stemT.symm⟩)
      (show y ∈ ({y,t} : Set V) by simp) h.symm
    have htZ : z ≠ t := by
      intro he
      have ht := R.dt
      rw [he.symm] at ht
      omega
    have h' : z = y ∨ z = t := by simpa using hmem
    exact h'.elim hzy htZ
  let ψ := T.col.kempeSwap p b z
  have hR := common_outside_swap_preserve hc R.edge T.col T.commonT (.inr rfl) hp hsep
  have hstar (v : V) (ed : (FanRoot G x y).Adj y v) :
      ψ.colour ed = T.col.colour ed :=
    T.col.kempeSwap_colour_of_not_reachable p b ed hsep
  have hsa : ψ.Missing s a := by
    by_cases hr : (T.col.twoColour p b).Reachable z s
    · apply (T.col.missing_kempeSwap p b a z s hr).2
      rw [Equiv.swap_apply_of_ne_of_ne hpa.symm T.distinct]
      exact T.missingS
    · exact (T.col.missing_kempeSwap_of_not_reachable p b a z s hr).2 T.missingS
  let U : CommonArmTable R a :=
    ⟨ψ,by rw [hR,hstar]; exact T.keepS,hsa,by rw [hR]; exact T.commonA,
      by rw [hR,hstar]; exact T.commonT,by rw [hstar]; exact T.distinct⟩
  have hf' : U.col.colour f = a := (hstar w f).trans hf
  have hg' : U.col.colour g = p := by
    change ψ.colour g = p
    rw [T.col.kempeSwap_colour_of_reachable p b g SimpleGraph.Reachable.rfl,hg]
    exact Equiv.swap_apply_right p b
  have hleg := U.common_stem_leg hc hzx hzy hzs hz f g hf'
  rw [hg'] at hleg
  change p = ψ.colour R.stemT at hleg
  rw [hstar] at hleg
  exact hpb hleg

/-- No low arm survives on the other common stem either.
This closes all full supports in a one-retained three-six fan. -/
theorem common_stem_no_remote (T : CommonArmTable R a) (hc : SevenCritical G)
    {w z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    (hz : G.degree z ≤ 5)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj z w)
    (hf : T.col.colour f = a) : False := by
  classical
  let b := T.col.colour R.stemT
  have hg := T.common_stem_leg hc hzx hzy hzs hz f g hf
  have hycount := T.col.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hycount
  obtain ⟨p,hp⟩ := card_pos.mp
    (show 0 < (T.col.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  have hpt := T.common_stem_leaf_present hc hzx hzy hzs hz f g hf hpy
  obtain ⟨q,hq⟩ := six_missing_singleton R.edge R.dt R.tx R.stemT.ne.symm T.col
  have hqt : T.col.Missing t q := by
    have h : q ∈ T.col.retainedMissing univ t := by rw [hq]; simp
    exact (mem_filter.mp h).2
  have hqy : ¬ T.col.Missing y q := fun h =>
    T.common_stem_leaf_present hc hzx hzy hzs hz f g hf h hqt
  have hqb : q ≠ b := by
    intro h
    exact hqt R.stemT.symm ((T.col.symmetric R.stemT.symm).trans h.symm)
  have hpb : p ≠ b := fun h => hpy R.stemT h.symm
  have hqA : T.col.Missing x q ∨ q = a := by
    by_cases hqx : T.col.Missing x q
    · exact .inl hqx
    · have hm : q ∈ commonPresent T.col := mem_filter.mpr ⟨mem_univ _,hqx,hqy⟩
      rw [T.palette hc] at hm
      simp only [mem_insert,mem_singleton] at hm
      exact .inr (hm.resolve_right hqb)
  obtain ⟨U,hu,_,hy',hstar⟩ := T.protected_swap hc R.tx R.stemT.ne.symm R.st.symm
    hpy hqA (.inr ⟨hqt,hpt⟩)
  have hf' : U.col.colour f = a := (hstar w f).trans hf
  have hpt' : U.col.Missing t p := by
    rw [hu]
    exact (T.col.missing_kempeSwap p q p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hqt)
  exact (U.common_stem_leaf_present hc hzx hzy hzs hz f g hf' ((hy' p).2 hpy)) hpt'

end CommonArmTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CommonArmTable.common_stem_leaf_present
#print axioms Main7A2.AuditSpecial.CommonArmTable.common_stem_no_remote
