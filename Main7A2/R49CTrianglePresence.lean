import Main7A2.R49CDoubleTriangleColours
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r49c_double_triangle_present (hc : SevenCritical G)
    {x y z u v : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z) :
    ∀ c ∈ commonPresent φ, ¬ φ.Missing z c := by
  classical
  obtain ⟨c,d,_,hpal,hf,h⟩ := r49c_double_triangle_colours hc e hx hy hyz hyu hyv hz huv φ f g j g' j'
  intro a ha hm
  rw [hpal,mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact hm f.symm ((φ.symmetric f.symm).trans hf)
  · rcases h with h | h
    · exact hm j'.symm ((φ.symmetric j'.symm).trans h.2.1)
    · exact hm j.symm ((φ.symmetric j.symm).trans h.2.1)

/-- Three physical triangles at a full--quartic stem are
impossible already in the two-colour shave. -/
theorem r49c_no_three_triangles (hc : SevenCritical G)
    {x y z u v w : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hyw : y ≠ w)
    (hz : G.degree z ≤ 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    (l : (FanRoot G x y).Adj x w) (n : (FanRoot G x y).Adj w z) : False := by
  classical
  obtain ⟨c,d,_,hpal,hf,h⟩ := r49c_double_triangle_colours hc e hx hy hyz hyu hyv hz huv φ f g j g' j'
  have hlc : φ.colour l ≠ c := fun he => φ.proper l f n.ne (he.trans hf.symm)
  have hnc : φ.colour n ≠ c := by
    intro he
    exact φ.proper n.symm f.symm l.ne.symm
      ((φ.symmetric n.symm).trans (he.trans (hf.symm.trans (φ.symmetric f.symm).symm)))
  have step (a : V) (b : V)
      (ga : (FanRoot G x y).Adj x a) (jb : (FanRoot G x y).Adj b z)
      (haw : a ≠ w) (hbw : b ≠ w) (hga : φ.colour ga = d)
      (hjb : φ.colour jb = d) : False := by
    have hld : φ.colour l ≠ d := fun h => φ.proper ga l haw (hga.trans h.symm)
    have hnd : φ.colour n ≠ d := by
      intro h
      exact φ.proper jb.symm n.symm hbw
        ((φ.symmetric jb.symm).trans (hjb.trans (h.symm.trans (φ.symmetric n.symm).symm)))
    have hn := r49c_full_quartic_triangle_cut hc e hx hy hyz hyw hz φ f l n
      (by rw [hpal]; simp [hlc,hld])
    rw [hpal,mem_insert,mem_singleton] at hn
    exact hn.elim hnc hnd
  rcases h with h | h
  · exact step u v g j' huw hvw h.1 h.2.1
  · exact step v u g' j hvw huw h.1 h.2.1

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_double_triangle_present
#print axioms Main7A2.AuditSpecial.r49c_no_three_triangles
