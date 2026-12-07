import Main7A2.R49CFullQuarticTriangleCut
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r49c_double_triangle_colours (hc : SevenCritical G)
    {x y z u v : V} (e : G.Adj x y) (hx : G.degree x = 7) (hy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (hz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z) :
    ∃ c d : Fin 7, c ≠ d ∧ commonPresent φ = {c,d} ∧ φ.colour f = c ∧
      ((φ.colour g = d ∧ φ.colour j' = d ∧
         φ.colour j ∉ commonPresent φ ∧ φ.colour g' ∉ commonPresent φ) ∨
       (φ.colour g' = d ∧ φ.colour j = d ∧
         φ.colour j' ∉ commonPresent φ ∧ φ.colour g ∉ commonPresent φ)) := by
  classical
  let c := φ.colour f
  have hcR : c ∈ commonPresent φ := r49c_full_quartic_stem_common hc e hx hy hyz hz φ f
  have hcard := commonPresent_card hc e φ
  rw [hx,hy] at hcard
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c}:Finset (Fin 7)).card < (commonPresent φ).card by simp; omega)
  have hcd : c ≠ d := fun h => hdn (by simp [h])
  have hpal : commonPresent φ = {c,d} := by
    symm
    apply eq_of_subset_of_card_le
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    · rw [card_pair hcd]; omega
  have cut {w : V} (hyw : y ≠ w) (a : (FanRoot G x y).Adj x w)
      (b : (FanRoot G x y).Adj w z) :
      φ.colour a = d ∨ φ.colour b = d := by
    have ha : φ.colour a ≠ c := φ.proper a f b.ne
    have hb : φ.colour b ≠ c := by
      intro h
      exact φ.proper b.symm f.symm a.ne.symm
        ((φ.symmetric b.symm).trans (h.trans (φ.symmetric f.symm).symm))
    by_cases h : φ.colour a = d
    · exact .inl h
    · have hh := r49c_full_quartic_triangle_cut hc e hx hy hyz hyw hz φ f a b
        (by rw [hpal]; simp [ha,h])
      rw [hpal,mem_insert,mem_singleton] at hh
      exact .inr (hh.resolve_left hb)
  have h1 := cut hyu g j
  have h2 := cut hyv g' j'
  have hg : φ.colour g ≠ c := φ.proper g f j.ne
  have hg' : φ.colour g' ≠ c := φ.proper g' f j'.ne
  have hj : φ.colour j ≠ c := by
    intro h
    exact φ.proper j.symm f.symm g.ne.symm
      ((φ.symmetric j.symm).trans (h.trans (φ.symmetric f.symm).symm))
  have hj' : φ.colour j' ≠ c := by
    intro h
    exact φ.proper j'.symm f.symm g'.ne.symm
      ((φ.symmetric j'.symm).trans (h.trans (φ.symmetric f.symm).symm))
  refine ⟨c,d,hcd,hpal,rfl,?_⟩
  rcases h1 with h | h
  · have hn : φ.colour g' ≠ d := fun he => φ.proper g g' huv (h.trans he.symm)
    have h' := h2.resolve_left hn
    have hnj : φ.colour j ≠ d := fun he => φ.proper g.symm j f.ne
      ((φ.symmetric g.symm).trans (h.trans he.symm))
    exact .inl ⟨h,h',by rw [hpal]; simp [hj,hnj],by rw [hpal]; simp [hg',hn]⟩
  · have hn : φ.colour j' ≠ d := by
      intro he
      exact φ.proper j.symm j'.symm huv
        ((φ.symmetric j.symm).trans (h.trans (he.symm.trans (φ.symmetric j'.symm).symm)))
    have h' := h2.resolve_right hn
    have hng : φ.colour g ≠ d := fun he => φ.proper g g' huv (he.trans h'.symm)
    exact .inr ⟨h',h,by rw [hpal]; simp [hj',hn],by rw [hpal]; simp [hg,hng]⟩

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r49c_double_triangle_colours
