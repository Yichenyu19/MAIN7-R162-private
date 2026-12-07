import Main7A2.AuditFiveSixOneRetainedPrivate
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y s t : V} {R : TwoSixRoot G x y s t} {a : Fin 7}

/-- One retained six stem, with its unique missing common colour
fixed. The other six stem is the other common colour. -/
structure CommonArmTable (R : TwoSixRoot G x y s t) (a : Fin 7) where
  col : ProperEdgeColouring (FanRoot G x y) 7
  keepS : col.colour R.stemS ∉ commonPresent col
  missingS : col.Missing s a
  commonA : a ∈ commonPresent col
  commonT : col.colour R.stemT ∈ commonPresent col
  distinct : a ≠ col.colour R.stemT

namespace CommonArmTable

theorem palette (T : CommonArmTable R a) (hc : SevenCritical G) :
    commonPresent T.col = {a,T.col.colour R.stemT} := by
  classical
  have h := commonPresent_card hc R.edge T.col
  have hx := R.dx
  have hy := R.dy
  symm
  apply eq_of_subset_of_card_le
  · intro c hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact T.commonA
    · exact T.commonT
  · rw [card_pair T.distinct]
    omega

/-- Every exterior endpoint exchange between a missing colour of
the five root and either a missing colour of the six root or the
missing common colour of its retained leaf preserves the table. -/
theorem protected_swap (T : CommonArmTable R a) (hc : SevenCritical G)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) (hzs : z ≠ s)
    {p q : Fin 7} (hp : T.col.Missing y p)
    (hq : T.col.Missing x q ∨ q = a)
    (hz : (T.col.Missing z p ∧ ¬ T.col.Missing z q) ∨
      (T.col.Missing z q ∧ ¬ T.col.Missing z p)) :
    ∃ U : CommonArmTable R a, U.col = T.col.kempeSwap p q z ∧
      commonPresent U.col = commonPresent T.col ∧
      (∀ c, U.col.Missing y c ↔ T.col.Missing y c) ∧
      (∀ v (ed : (FanRoot G x y).Adj y v), U.col.colour ed = T.col.colour ed) := by
  classical
  have hpout : p ∉ commonPresent T.col := fun h => (mem_filter.mp h).2.2 hp
  have hpa : p ≠ a := fun h => hpout (h.symm ▸ T.commonA)
  have hez : ∃! w, (T.col.twoColour p q).Adj z w := by
    rcases hz with h | h
    · exact NearOrbit.endpoint_of_missing_present T.col h.1 h.2
    · exact NearOrbit.endpoint_of_present_missing T.col h.2 h.1
  let ψ := T.col.kempeSwap p q z
  have hpair : ¬ (T.col.twoColour p q).Reachable z y ∧
      commonPresent ψ = commonPresent T.col ∧ ψ.Missing s a := by
    rcases hq with hqx | hqa
    · have hqy : ¬ T.col.Missing y q :=
        fun h => hc.no_seven_colour ⟨T.col.restoreEdge q hqx h⟩
      have hpx : ¬ T.col.Missing x p :=
        fun h => hc.no_seven_colour ⟨T.col.restoreEdge p h hp⟩
      have hqout : q ∉ commonPresent T.col := fun h => (mem_filter.mp h).2.1 hqx
      have hqa : q ≠ a := fun h => hqout (h.symm ▸ T.commonA)
      have hroot := T.col.reachable_missing_of_uncolourable hc.no_seven_colour q p hqx hp
      have heq : T.col.twoColour q p = T.col.twoColour p q := by
        ext u v
        constructor <;> rintro ⟨ed,h | h⟩
        · exact ⟨ed,.inr h⟩
        · exact ⟨ed,.inl h⟩
        · exact ⟨ed,.inr h⟩
        · exact ⟨ed,.inl h⟩
      rw [heq] at hroot
      have hsep : ¬ (T.col.twoColour p q).Reachable z y := by
        intro h
        exact T.col.three_kempe_ends_separate R.edge.ne.symm hzy.symm hzx.symm
          (NearOrbit.endpoint_of_missing_present T.col hp hqy)
          (NearOrbit.endpoint_of_present_missing T.col hpx hqx)
          hez hroot.symm h.symm
      refine ⟨hsep,common_palette_swap_outside hc R.edge T.col z hpout hqout,?_⟩
      by_cases hr : (T.col.twoColour p q).Reachable z s
      · apply (T.col.missing_kempeSwap p q a z s hr).2
        rw [Equiv.swap_apply_of_ne_of_ne hpa.symm hqa.symm]
        exact T.missingS
      · exact (T.col.missing_kempeSwap_of_not_reachable p q a z s hr).2 T.missingS
    · subst q
      have hps : ¬ T.col.Missing s p := fun h => hpout
        (five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx
          T.col R.stemS T.keepS h)
      have hsy := five_six_retained_six_link hc R.edge R.dx R.dy R.ds R.sx
        T.col R.stemS T.keepS a p T.missingS hpout (hp R.stemS) (.inr rfl) hp
      have hsep : ¬ (T.col.twoColour p a).Reachable z y := by
        intro h
        exact T.col.three_kempe_ends_separate R.stemS.ne hzy.symm hzs.symm
          (NearOrbit.endpoint_of_missing_present T.col hp (mem_filter.mp T.commonA).2.2)
          (NearOrbit.endpoint_of_present_missing T.col hps T.missingS)
          hez hsy.symm h.symm
      have hsepS : ¬ (T.col.twoColour p a).Reachable z s :=
        fun h => hsep (h.trans hsy)
      exact ⟨hsep,common_outside_swap_preserve hc R.edge T.col T.commonA (.inr rfl) hp hsep,
        (T.col.missing_kempeSwap_of_not_reachable p a a z s hsepS).2 T.missingS⟩
  obtain ⟨hsep,hR,hs⟩ := hpair
  have hstar (v : V) (ed : (FanRoot G x y).Adj y v) :
      ψ.colour ed = T.col.colour ed :=
    T.col.kempeSwap_colour_of_not_reachable p q ed hsep
  let U : CommonArmTable R a :=
    ⟨ψ,by rw [hR,hstar]; exact T.keepS,hs,by rw [hR]; exact T.commonA,
      by rw [hR,hstar]; exact T.commonT,by rw [hstar]; exact T.distinct⟩
  exact ⟨U,rfl,hR,fun c => T.col.missing_kempeSwap_of_not_reachable p q c z y hsep,hstar⟩

end CommonArmTable
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.CommonArmTable.palette
#print axioms Main7A2.AuditSpecial.CommonArmTable.protected_swap
