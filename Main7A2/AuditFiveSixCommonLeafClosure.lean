import Main7A2.AuditFiveSixRemoteSixDisjoint
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2200000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A retained low arm cannot use the colour of a common six
stem. The common six leaf's unique missing colour can always be
moved into the five root's missing palette, while preserving the
entire real five-root star and the low leg. -/
theorem five_six_common_leaf_no_remote_leg (hc : SevenCritical G)
    {x y s t w z : V} (R : TwoSixRoot G x y s t)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (hf : φ.colour f ∉ commonPresent φ)
    (hs : φ.colour R.stemS ∉ commonPresent φ)
    (hcol : φ.colour g = φ.colour R.stemT) : False := by
  classical
  let b := φ.colour R.stemT
  have hbR : b ∈ commonPresent φ := by
    change φ.colour R.stemT ∈ commonPresent φ
    rw [← hcol]
    exact five_six_one_retained_six_no_double_arm hc R.edge R.dx R.dy
      hxw hxz hyz hz R.ds R.sx φ f g R.stemS hf hs
  have hcount := φ.degree_add_fanMissing R.edge y
  simp only [R.dy,or_true,ite_true] at hcount
  obtain ⟨p,hp⟩ := card_pos.mp
    (show 0 < (φ.retainedMissing univ y).card by omega)
  have hpy := (mem_filter.mp hp).2
  obtain ⟨m,hm⟩ := six_missing_singleton R.edge R.dt R.tx R.stemT.ne.symm φ
  have hmt : φ.Missing t m := by
    have h : m ∈ φ.retainedMissing univ t := by rw [hm]; simp
    exact (mem_filter.mp h).2
  have hpt := five_six_remote_common_leaf_present hc R hxw hxz hyz hz
    φ f g hf hs hcol hpy
  have hmy : ¬ φ.Missing y m := fun h =>
    five_six_remote_common_leaf_present hc R hxw hxz hyz hz φ f g hf hs hcol h hmt
  have hpout : p ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hpy
  have hmb : m ≠ b := by
    intro h
    exact hmt R.stemT.symm ((φ.symmetric R.stemT.symm).trans h.symm)
  have hpb : p ≠ b := by
    intro h
    exact hpout (h.symm ▸ hbR)
  have hpair : ¬ (φ.twoColour p m).Reachable t y ∧
      commonPresent (φ.kempeSwap p m t) = commonPresent φ := by
    by_cases hmR : m ∈ commonPresent φ
    · obtain ⟨a,ha⟩ := six_missing_singleton R.edge R.ds R.sx R.stemS.ne.symm φ
      have has : φ.Missing s a := by
        have h : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
        exact (mem_filter.mp h).2
      have haR := five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx
        φ R.stemS hs has
      have hab : a ≠ b := by
        intro h
        have hn := five_six_one_retained_leg_ne hc R.edge R.dx R.dy hxw hxz hyz hz
          R.ds R.sx φ f g R.stemS hf hs has
        exact hn (hcol.trans h.symm)
      have hcard := commonPresent_card hc R.edge φ
      have h2 : (commonPresent φ).card = 2 := by
        have hx := R.dx
        have hy := R.dy
        omega
      have h1 : ((commonPresent φ).erase b).card ≤ 1 := by
        rw [card_erase_of_mem hbR,h2]
      have ham : a = m :=
        card_le_one.mp h1 _ (mem_erase.mpr ⟨hab,haR⟩) _
          (mem_erase.mpr ⟨hmb,hmR⟩)
      have hms : φ.Missing s m := ham ▸ has
      have hps : ¬ φ.Missing s p := fun h => hpout
        (five_six_retained_six_missing hc R.edge R.dx R.dy R.ds R.sx φ R.stemS hs h)
      have hsy := five_six_retained_six_link hc R.edge R.dx R.dy R.ds R.sx
        φ R.stemS hs m p hms hpout (hpy R.stemS) (.inr rfl) hpy
      have hsep : ¬ (φ.twoColour p m).Reachable t y := by
        intro h
        exact φ.three_kempe_ends_separate R.stemS.ne R.stemT.ne R.st
          (NearOrbit.endpoint_of_missing_present φ hpy hmy)
          (NearOrbit.endpoint_of_present_missing φ hps hms)
          (NearOrbit.endpoint_of_present_missing φ hpt hmt) hsy.symm h.symm
      exact ⟨hsep,common_outside_swap_preserve hc R.edge φ hmR (.inr rfl) hpy hsep⟩
    · have hmx : φ.Missing x m := by
        by_contra h
        exact hmR (mem_filter.mpr ⟨mem_univ _,h,hmy⟩)
      have hpx : ¬ φ.Missing x p := fun h => hc.no_seven_colour ⟨φ.restoreEdge p h hpy⟩
      have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour m p hmx hpy
      have heq : φ.twoColour m p = φ.twoColour p m := by
        ext u v
        constructor <;> rintro ⟨ed,h | h⟩
        · exact ⟨ed,.inr h⟩
        · exact ⟨ed,.inl h⟩
        · exact ⟨ed,.inr h⟩
        · exact ⟨ed,.inl h⟩
      rw [heq] at hroot
      have hsep : ¬ (φ.twoColour p m).Reachable t y := by
        intro h
        exact φ.three_kempe_ends_separate R.edge.ne.symm R.stemT.ne R.tx.symm
          (NearOrbit.endpoint_of_missing_present φ hpy hmy)
          (NearOrbit.endpoint_of_present_missing φ hpx hmx)
          (NearOrbit.endpoint_of_present_missing φ hpt hmt) hroot.symm h.symm
      exact ⟨hsep,common_palette_swap_outside hc R.edge φ t hpout hmR⟩
  obtain ⟨hsep,hR⟩ := hpair
  let ψ := φ.kempeSwap p m t
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p m f hsep]
    exact hf
  have hs' : ψ.colour R.stemS ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable p m R.stemS hsep]
    exact hs
  have hb' : ψ.colour R.stemT = b :=
    φ.kempeSwap_colour_of_not_reachable p m R.stemT hsep
  have hg' : ψ.colour g = b := by
    by_cases hr : (φ.twoColour p m).Reachable t w
    · rw [φ.kempeSwap_colour_of_reachable p m g hr,hcol]
      change Equiv.swap p m b = b
      exact Equiv.swap_apply_of_ne_of_ne hpb.symm hmb.symm
    · rw [φ.kempeSwap_colour_of_not_reachable p m g hr,hcol]
  have hpy' : ψ.Missing y p :=
    (φ.missing_kempeSwap_of_not_reachable p m p t y hsep).2 hpy
  have hpt' : ψ.Missing t p :=
    (φ.missing_kempeSwap p m p t t SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hmt)
  exact (five_six_remote_common_leaf_present hc R hxw hxz hyz hz
    ψ f g hf' hs' (hg'.trans hb'.symm) hpy') hpt'

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_six_common_leaf_no_remote_leg
