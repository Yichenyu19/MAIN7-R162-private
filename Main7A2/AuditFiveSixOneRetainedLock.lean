import Main7A2.AuditFiveSixOneRetainedArm
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem common_palette_swap_outside (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {a b : Fin 7} (z : V) (ha : a ∉ commonPresent φ) (hb : b ∉ commonPresent φ) :
    commonPresent (φ.kempeSwap a b z) = commonPresent φ := by
  classical
  let ψ := φ.kempeSwap a b z
  have sub : commonPresent φ ⊆ commonPresent ψ := by
    intro c hc'
    obtain ⟨_,hx,hy⟩ := mem_filter.mp hc'
    have hca : c ≠ a := fun h => ha (h ▸ hc')
    have hcb : c ≠ b := fun h => hb (h ▸ hc')
    have hp (v : V) (hv : ¬ φ.Missing v c) : ¬ ψ.Missing v c := by
      intro h
      by_cases hr : (φ.twoColour a b).Reachable z v
      · have h' := (φ.missing_kempeSwap a b c z v hr).1 h
        rw [Equiv.swap_apply_of_ne_of_ne hca hcb] at h'
        exact hv h'
      · exact hv ((φ.missing_kempeSwap_of_not_reachable a b c z v hr).1 h)
    exact mem_filter.mpr ⟨mem_univ _,hp x hx,hp y hy⟩
  have h1 := commonPresent_card hc e φ
  have h2 := commonPresent_card hc e ψ
  exact (eq_of_subset_of_card_le sub (by omega)).symm

theorem outside_swap_keeps_outside (hc : SevenCritical G)
    {x y u v : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    {a b : Fin 7} (z : V) (ha : a ∉ commonPresent φ) (hb : b ∉ commonPresent φ)
    (f : (FanRoot G x y).Adj u v) (hf : φ.colour f ∉ commonPresent φ) :
    (φ.kempeSwap a b z).colour f ∉ commonPresent (φ.kempeSwap a b z) := by
  rw [common_palette_swap_outside hc e φ z ha hb]
  by_cases h : (φ.twoColour a b).Reachable z u
  · rw [φ.kempeSwap_colour_of_reachable a b f h]
    by_cases h1 : φ.colour f = a
    · rw [h1,Equiv.swap_apply_left]; exact hb
    by_cases h2 : φ.colour f = b
    · rw [h2,Equiv.swap_apply_right]; exact ha
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact hf
  · rw [φ.kempeSwap_colour_of_not_reachable a b f h]
    exact hf

/-- If a retained six neighbour misses gamma, no retained remote
low arm can have gamma as its leg when a missing colour of the
remote endpoint is already missing at the five root. -/
theorem five_six_one_retained_leg_ne_of_missing_y (hc : SevenCritical G)
    {x y w z s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hxw : x ≠ w) (hxz : x ≠ z) (hyz : y ≠ z) (hz : G.degree z ≤ 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (g : (FanRoot G x y).Adj w z)
    (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ)
    {m γ : Fin 7} (hsg : φ.Missing s γ) (hmy : φ.Missing y m)
    (hzm : φ.Missing z m) :
    φ.colour g ≠ γ := by
  classical
  intro hg
  have hγR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsg
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hmy
  have hsm : ¬ φ.Missing s m := fun h => hmout
    (five_six_retained_six_missing hc e hx hy hs hsx φ l hl h)
  have hzg : ¬ φ.Missing z γ := fun h => h g.symm ((φ.symmetric g).symm.trans hg)
  have hsz : s ≠ z := by intro h; rw [h] at hs; omega
  have hlk := five_six_retained_six_link hc e hx hy hs hsx φ l hl γ m hsg hmout
    (hmy l) (.inr rfl) hmy
  have hsep : ¬ (φ.twoColour m γ).Reachable z y := by
    intro h
    exact φ.three_kempe_ends_separate l.ne hyz hsz
      (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hγR).2.2)
      (NearOrbit.endpoint_of_present_missing φ hsm hsg)
      (NearOrbit.endpoint_of_missing_present φ hzm hzg) hlk.symm h.symm
  let ψ := φ.kempeSwap m γ z
  have hR : commonPresent ψ = commonPresent φ :=
    common_outside_swap_preserve hc e φ hγR (.inr rfl) hmy hsep
  have hf' : ψ.colour f ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m γ f hsep]
    exact hf
  have hl' : ψ.colour l ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_not_reachable m γ l hsep]
    exact hl
  have hzw : (φ.twoColour m γ).Reachable z w :=
    (show (φ.twoColour m γ).Adj z w from ⟨g.symm,.inr ((φ.symmetric g).symm.trans hg)⟩).reachable
  have hg' : ψ.colour g ∉ commonPresent ψ := by
    rw [hR,φ.kempeSwap_colour_of_reachable m γ g hzw,hg,Equiv.swap_apply_right]
    exact hmout
  exact hg' (five_six_one_retained_six_no_double_arm hc e hx hy hxw hxz hyz hz hs hsx ψ f g l hf' hl')

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.common_palette_swap_outside
#print axioms Main7A2.AuditSpecial.outside_swap_keeps_outside
#print axioms Main7A2.AuditSpecial.five_six_one_retained_leg_ne_of_missing_y
