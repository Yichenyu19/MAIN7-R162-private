import Main7A2.AuditR66CubicTriangleCapacity
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a five-owner of two C triangles, the second six stem
is common in every genuine six-root table, by an actual fan move. -/
theorem r66_two_C_second_six_common (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y s w u : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hwC : w ∈ clmzC G) (huC : u ∈ clmzC G) (hwu : w ≠ u)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s)
    (f : (FanRoot G x y).Adj y w) (j : (FanRoot G x y).Adj y u) :
    φ.colour l ∈ commonPresent φ := by
  classical
  by_contra hl
  have hf : φ.colour f ∈ commonPresent φ := by
    by_contra hn
    exact r66_retained_C_six_impossible hc h5 hz2 e hx hy hwC hs hsx φ f l hn hl
  have hj : φ.colour j ∈ commonPresent φ := by
    by_contra hn
    exact r66_retained_C_six_impossible hc h5 hz2 e hx hy huC hs hsx φ j l hn hl
  have hfj := φ.proper f j hwu
  obtain ⟨c,hc'⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsc : φ.Missing s c := (mem_filter.mp (show c ∈ φ.retainedMissing univ s by rw [hc']; simp)).2
  have hcR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsc
  have hcard := commonPresent_card hc e φ
  rw [hx,hy] at hcard
  have hpal : commonPresent φ = {φ.colour f,φ.colour j} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [card_pair hfj]; omega
  have hmx : φ.Missing x (φ.colour l) := by
    by_contra hn
    exact hl (mem_filter.mpr ⟨mem_univ _,hn,fun h => h l rfl⟩)
  obtain ⟨ψ,hkeep,_,haway,_,hfill,hm⟩ := quartic_move_root φ e l hmx
  have e' := (fanRoot_adj_iff.mp l).1.symm
  have k : (FanRoot G s y).Adj y x := (fanRoot_adj_of_ne e hsx.symm e.ne).symm
  have hk : ψ.colour k ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.1 (by rw [hfill k]; exact hm)
  have hsc' := haway l.ne.symm hsx hsc
  have finish {v : V} (hvC : v ∈ clmzC G) (g : (FanRoot G x y).Adj y v)
      (hg : c = φ.colour g) : False := by
    have hv7 := ((mem_clmzC G v).1 hvC).1
    have hvs : v ≠ s := by intro h; rw [h,hs] at hv7; omega
    have g' : (FanRoot G s y).Adj y v := (fanRoot_adj_of_ne (fanRoot_adj_iff.mp g).1.symm hvs g.ne.symm).symm
    have hg' : ψ.colour g' ∉ commonPresent ψ := fun h => (mem_filter.mp h).2.1 (by rw [hkeep g g',← hg]; exact hsc')
    exact r66_retained_C_six_impossible hc h5 hz2 e' hs hy hvC hx hsx.symm ψ g' k hg' hk
  rw [hpal] at hcR
  simp only [mem_insert,mem_singleton] at hcR
  exact hcR.elim (finish hwC f) (finish huC j)

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r66_two_C_second_six_common
