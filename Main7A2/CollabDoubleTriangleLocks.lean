import Main7A2.R49CTrianglePresence
import Main7A2.AuditR116OnePalette
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
open ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z : V}

/-- A universally presented common palette forces the missing-colour
endpoint at the exterior vertex to be linked to its missing root. -/
theorem collab_double_triangle_palette_lock (hc : SevenCritical G)
    (e : G.Adj x y)
    (H : ∀ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      ∀ r ∈ commonPresent ψ, ¬ ψ.Missing z r)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {r b : Fin 7}
    (hr : r ∈ commonPresent φ) (hbz : φ.Missing z b) :
    (φ.Missing x b → (φ.twoColour r b).Reachable z x) ∧
    (φ.Missing y b → (φ.twoColour r b).Reachable z y) := by
  classical
  have hrx := (mem_filter.mp hr).2.1
  have hry := (mem_filter.mp hr).2.2
  let ψ := φ.kempeSwap r b z
  have hzr : ψ.Missing z r := (φ.missing_kempeSwap r b r z z
    SimpleGraph.Reachable.rfl).2 (by rw [Equiv.swap_apply_left]; exact hbz)
  constructor
  · intro hb
    by_contra hn
    have hby : ¬ φ.Missing y b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b hb h⟩
    have hx : ¬ ψ.Missing x r := fun h => hrx
      ((φ.missing_kempeSwap_of_not_reachable r b r z x hn).1 h)
    exact H ψ r (mem_filter.mpr ⟨mem_univ _,hx,(swap_present_both φ r b z y hry hby).1⟩) hzr
  · intro hb
    by_contra hn
    have hbx : ¬ φ.Missing x b := fun h => hc.no_seven_colour ⟨φ.restoreEdge b h hb⟩
    have hy : ¬ ψ.Missing y r := fun h => hry
      ((φ.missing_kempeSwap_of_not_reachable r b r z y hn).1 h)
    exact H ψ r (mem_filter.mpr ⟨mem_univ _,(swap_present_both φ r b z x hrx hbx).1,hy⟩) hzr

/-- In the physical double triangle the missing-colour exchange from
z must also traverse the full root, even when its endpoint is y. -/
theorem collab_double_triangle_full_lock (hc : SevenCritical G)
    {u v : V} (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) {r b : Fin 7}
    (hr : r ∈ commonPresent φ) (hbz : φ.Missing z b) :
    (φ.twoColour r b).Reachable z x := by
  classical
  have H (ψ : ProperEdgeColouring (FanRoot G x y) 7) :
      ∀ c ∈ commonPresent ψ, ¬ ψ.Missing z c :=
    r49c_double_triangle_present hc e dx dy hyz hyu hyv dz huv ψ f g j g' j'
  by_cases hbx : φ.Missing x b
  · exact (collab_double_triangle_palette_lock hc e H φ hr hbz).1 hbx
  have hby : φ.Missing y b := by
    by_contra h
    exact H φ b (mem_filter.mpr ⟨mem_univ _,hbx,h⟩) hbz
  have hzy := (collab_double_triangle_palette_lock hc e H φ hr hbz).2 hby
  obtain ⟨c,d,hcd,hpal,hf,hpat⟩ :=
    r49c_double_triangle_colours hc e dx dy hyz hyu hyv dz huv φ f g j g' j'
  have hr' : r = c ∨ r = d := by simpa only [hpal,mem_insert,mem_singleton] using hr
  rcases hr' with h | h
  · subst r
    exact (show (φ.twoColour c b).Adj x z from ⟨f,.inl hf⟩).reachable.symm
  · subst r
    by_contra hsep
    let ψ := φ.kempeSwap d b z
    have hyd : ψ.Missing y d := (φ.missing_kempeSwap d b d z y hzy).2
      (by rw [Equiv.swap_apply_left]; exact hby)
    have step {a : V} (hya : y ≠ a) (l : (FanRoot G x y).Adj x a)
        (n : (FanRoot G x y).Adj a z)
        (hl : φ.colour l = d) (hn : φ.colour n ∉ commonPresent φ) : False := by
      have hld : ψ.colour l = d := (φ.kempeSwap_colour_of_not_reachable d b l hsep).trans hl
      have hnl : ψ.colour l ∉ commonPresent ψ := fun h =>
        (mem_filter.mp h).2.2 (hld.symm ▸ hyd)
      have hnd : φ.colour n ≠ d := fun h => hn (by rw [h,hpal]; simp)
      have hnb : φ.colour n ≠ b := fun h => hbz n.symm ((φ.symmetric n.symm).trans h)
      have hfix : ψ.colour n = φ.colour n := by
        calc
          ψ.colour n = ψ.colour n.symm := ψ.symmetric n
          _ = Equiv.swap d b (φ.colour n.symm) := φ.kempeSwap_colour_of_reachable d b n.symm SimpleGraph.Reachable.rfl
          _ = φ.colour n := by rw [φ.symmetric n.symm,Equiv.swap_apply_of_ne_of_ne hnd hnb]
      have hn' := r49c_full_quartic_triangle_cut hc e dx dy hyz hya dz ψ f l n hnl
      have hx' := (mem_filter.mp hn').2.1
      have hy' := (mem_filter.mp hn').2.2
      apply hn
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · intro h
        exact hx' (hfix.symm ▸ (fixed_missing_iff φ d b (φ.colour n) z x hnd hnb).2 h)
      · intro h
        exact hy' (hfix.symm ▸ (fixed_missing_iff φ d b (φ.colour n) z y hnd hnb).2 h)
    rcases hpat with h | h
    · exact step hyu g j h.1 h.2.2.1
    · exact step hyv g' j' h.1 h.2.2.1

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.collab_double_triangle_palette_lock
#print axioms Main7A2.AuditSpecial.collab_double_triangle_full_lock
