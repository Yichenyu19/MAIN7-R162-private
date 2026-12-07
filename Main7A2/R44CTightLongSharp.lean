import Main7A2.R44CMiddleColourLock
import Main7A2.TightLongPhysical
open Main7 Finset
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
namespace Main7A2.TightPalette.LongPath
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {k : ℕ} {x y : V}
variable (L : LongPath G x y) {A : Finset (Fin k)}

theorem r44c_first_present_middle_B (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k) (hmB : L.m T ∉ A) :
    ¬ T.col.Missing L.t (L.c T) := by
  intro hc
  have hm := L.r44c_middle_present T hG hA hB ht
  obtain ⟨U,hU,hsep,hmiss,_,_,_,hfar⟩ := third_swap_exact T hG L.root.ne L.tx L.ty
    (L.c_mem T) hmB (.inl ⟨hc,hm⟩)
  have e : (T.col.twoColour (L.c T) (L.m T)).Adj y L.r := ⟨L.first,.inl rfl⟩
  have hn : ¬ (T.col.twoColour (L.c T) (L.m T)).Reachable L.t L.r :=
    fun h => hsep (h.trans e.reachable.symm)
  have he : L.m U = L.m T := hfar _ _ L.middle hn
  have h : U.col.Missing L.t (L.m U) := by
    rw [he,hmiss,Equiv.swap_apply_right]
    exact hc
  exact L.r44c_middle_present U hG hA hB ht h

theorem r44c_first_present (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card)
    (ht : G.degree L.t + 2 ≤ k) :
    ¬ T.col.Missing L.t (L.c T) := by
  classical
  intro hc
  obtain ⟨b,hb,hbc,hbl⟩ := r44c_opposite_spare hA hB (L.c T) (L.c T) (L.l T)
  have hbB : b ∉ A := by have h := L.c_mem T; tauto
  obtain ⟨U,hub,huc,hcu,_,_⟩ := L.r44c_vacancy_avoid T hG hA hB ht hc hbc hbl
  have hcU : U.col.Missing L.t (L.c U) := by rw [hcu]; exact huc
  by_cases hmB : L.m U ∉ A
  · exact L.r44c_first_present_middle_B U hG hA hB ht hmB hcU
  have hmA : L.m U ∈ A := by tauto
  have hm := L.r44c_middle_present U hG hA hB ht
  obtain ⟨W,hW,_,hmiss,hy,_,_,_⟩ := third_swap_exact U hG L.root.ne L.tx L.ty
    hmA hbB (.inr ⟨hm,hub⟩)
  have hmid : W.col.Missing L.t (L.m U) := (hmiss _).2 (by rw [Equiv.swap_apply_left]; exact hub)
  have hcw : L.c W = L.c U := hy _ L.first
  have hcv : W.col.Missing L.t (L.c W) := by
    rw [hcw,hmiss,Equiv.swap_apply_of_ne_of_ne (L.c_ne_m U)
      (show L.c U ≠ b from fun h => hbB (h ▸ L.c_mem U))]
    exact hcU
  by_cases hr : (U.col.twoColour (L.m U) b).Reachable L.t L.r
  · have hmw : L.m W = b := by
      unfold m
      rw [hW,U.col.kempeSwap_colour_of_reachable (L.m U) b L.middle hr,
        show U.col.colour L.middle = L.m U from rfl,Equiv.swap_apply_left]
    exact L.r44c_first_present_middle_B W hG hA hB ht (by rw [hmw]; exact hbB) hcv
  · have hmw : L.m W = L.m U := by
      unfold m
      rw [hW,U.col.kempeSwap_colour_of_not_reachable (L.m U) b L.middle hr]
    exact L.r44c_middle_present W hG hA hB ht (by rw [hmw]; exact hmid)

/-- Three-edge palette lock when both root palettes have size
at least three. This is the sharp missing-two exclusion. -/
theorem r44c_degree_bound (T : Table G x y k A) (hG : ¬ HasKColouring G k)
    (hA : 3 ≤ A.card) (hB : 3 ≤ (univ \ A).card) :
    k ≤ G.degree L.t + 1 := by
  classical
  by_contra hn
  have ht : G.degree L.t + 2 ≤ k := by omega
  have hc := L.r44c_first_present T hG hA hB ht
  obtain ⟨q,hq,hqc⟩ := L.r44c_other_vacancy T ht (L.c T)
  obtain ⟨b,hb,hbq,hbl⟩ := r44c_opposite_spare hA hB (L.c T) q (L.l T)
  have hbB : b ∉ A := by have h := L.c_mem T; tauto
  obtain ⟨U,hub,_,hcu,_,_⟩ := L.r44c_vacancy_avoid T hG hA hB ht hq hbq hbl
  have hcp := L.r44c_first_present U hG hA hB ht
  obtain ⟨W,hm,hy,_,_⟩ := L.r44c_cross_swap U hG
    (show b ∈ A ↔ L.c U ∉ A by have h := L.c_mem U; tauto) hub hcp
  have he : L.c W = L.c U := hy _ L.first
  exact L.r44c_first_present W hG hA hB ht (by rw [he,hm,Equiv.swap_apply_right]; exact hub)

end Main7A2.TightPalette.LongPath

namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

theorem r44c_tight_long_degree_six (hc : SevenCritical G)
    {x y r s t : V} (e : G.Adj x y)
    (hx : G.degree x = 4 ∨ G.degree x = 5)
    (htight : G.degree x + G.degree y = 9)
    (e₁ : G.Adj y r) (e₂ : G.Adj r s) (e₃ : G.Adj s t)
    (hxr : x ≠ r) (hxs : x ≠ s) (hxt : x ≠ t)
    (hys : y ≠ s) (hyt : y ≠ t) (hrt : r ≠ t) :
    6 ≤ G.degree t := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  obtain ⟨A,T,hφ⟩ := TightPalette.exists_table hc.no_seven_colour e htight φ
  let L : TightPalette.LongPath G x y :=
    ⟨r,s,t,e,(fanRoot_adj_of_ne e₁.symm hxr.symm e₁.ne.symm).symm,
      fanRoot_adj_of_ne e₂ hxr.symm e₁.ne.symm,
      fanRoot_adj_of_ne e₃.symm hxt.symm hyt.symm,
      hys,hrt,hxt.symm,hyt.symm⟩
  have hX : A = T.col.retainedMissing univ x := by
    ext a
    simp [ProperEdgeColouring.retainedMissing,T.missX]
  have hY : univ \ A = T.col.retainedMissing univ y := by
    ext a
    simp [ProperEdgeColouring.retainedMissing,T.missY]
  have h1 := T.col.degree_add_fanMissing e x
  have h2 := T.col.degree_add_fanMissing e y
  simp only [true_or,ite_true] at h1
  simp only [or_true,ite_true] at h2
  rw [← hX] at h1
  rw [← hY] at h2
  have h := L.r44c_degree_bound T hc.no_seven_colour (by omega) (by omega)
  change 7 ≤ G.degree t + 1 at h
  omega

end Main7A2
#print axioms Main7A2.TightPalette.LongPath.r44c_degree_bound
#print axioms Main7A2.r44c_tight_long_degree_six
