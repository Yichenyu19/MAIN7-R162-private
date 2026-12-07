import Main7A2.AuditFiveSixOneRetainedPaymentClosure
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def FiveUnpaid (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  clmzCharge G y < (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ)

theorem unpaid_six_stem_common (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : FiveUnpaid G y) : φ.colour R.stemS ∈ commonPresent φ := by
  classical
  by_contra hn
  exact (not_lt_of_ge (five_six_one_retained_payment_closed hc R φ hn)) hu

theorem TwoSixRoot.flip {x y s t : V} (R : TwoSixRoot G x y s t) :
    TwoSixRoot G x y t s :=
  ⟨R.edge,R.dx,R.dy,R.dt,R.ds,R.tx,R.sx,R.st.symm,R.stemT,R.stemS⟩

theorem unpaid_six_common_palette (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : FiveUnpaid G y) :
    commonPresent φ = {φ.colour R.stemS,φ.colour R.stemT} := by
  classical
  have hs := unpaid_six_stem_common hc R φ hu
  have ht := unpaid_six_stem_common hc R.flip φ hu
  have hne := φ.proper R.stemS R.stemT R.st
  have hcard := commonPresent_card hc R.edge φ
  rw [R.dx,R.dy] at hcard
  symm
  apply eq_of_subset_of_card_le
  · intro c h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hs
    · exact ht
  · rw [card_pair hne]
    omega

/-- Every missing colour at the six root locks to either common
stem in the unpaid branch, by R50, without any extra leaf premise. -/
theorem unpaid_both_common_root_link (hc : SevenCritical G)
    {x y s t : V} (R : TwoSixRoot G x y s t)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hu : FiveUnpaid G y) {m : Fin 7} (hm : φ.Missing x m) :
    (φ.twoColour m (φ.colour R.stemS)).Reachable x y := by
  classical
  by_contra hn
  let a := φ.colour R.stemS
  let ψ := φ.kempeSwap m a x
  have hxa : ψ.Missing x a :=
    (φ.missing_kempeSwap m a a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_right]; exact hm)
  have hcol : ψ.colour R.stemS = a :=
    φ.kempeSwap_colour_of_not_reachable m a R.stemS hn
  exact (mem_filter.mp (unpaid_six_stem_common hc R ψ hu)).2.1
    (hcol.symm ▸ hxa)

/-- Outside root exchanges from an exterior endpoint preserve the
entire root star and common palette. -/
theorem five_six_exterior_outside_swap (hc : SevenCritical G)
    {x y z : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y)
    {m p : Fin 7} (hm : φ.Missing x m) (hp : φ.Missing y p)
    (hz : φ.Missing z m ∨ φ.Missing z p) :
    ¬ (φ.twoColour m p).Reachable z x ∧
    ¬ (φ.twoColour m p).Reachable z y := by
  classical
  have hmp := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hm hp
  have hxm : ¬ φ.Missing x p := fun h => hc.no_seven_colour ⟨φ.restoreEdge p h hp⟩
  have hyp : ¬ φ.Missing y m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hm h⟩
  have hsep : ¬ (φ.twoColour m p).Reachable z x := by
    intro hr
    by_cases hzm : φ.Missing z m
    · by_cases hzp : φ.Missing z p
      · exact hzx (NearOrbit.isolated_of_two_missing φ hzm hzp hr).symm
      · exact φ.three_kempe_ends_separate e.ne hzx.symm hzy.symm
          (NearOrbit.endpoint_of_missing_present φ hm hxm)
          (NearOrbit.endpoint_of_present_missing φ hyp hp)
          (NearOrbit.endpoint_of_missing_present φ hzm hzp) hmp hr.symm
    · have hzp := hz.resolve_left hzm
      exact φ.three_kempe_ends_separate e.ne hzx.symm hzy.symm
        (NearOrbit.endpoint_of_missing_present φ hm hxm)
        (NearOrbit.endpoint_of_present_missing φ hyp hp)
        (NearOrbit.endpoint_of_present_missing φ hzm hzp) hmp hr.symm
  exact ⟨hsep,fun h => hsep (h.trans hmp.symm)⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.unpaid_six_stem_common
#print axioms Main7A2.AuditSpecial.unpaid_six_common_palette
#print axioms Main7A2.AuditSpecial.unpaid_both_common_root_link
#print axioms Main7A2.AuditSpecial.five_six_exterior_outside_swap
