import Main7A2.Lean1R143DoubleTriangleSquare
import Main7A2.NearOrbitPhysicalSlots

open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z u v : V}

/-- The alternating square is its own two-colour component.
Swapping it interchanges the two equal-vacancy ends of the
root link. This contradicts separation of the third endpoint. -/
theorem alternating_square_same_vacancy_impossible (hc : SevenCritical G)
    (e : G.Adj x y)
    (hxz : x ≠ z) (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z)
    {a d b : Fin 7} (ha : φ.Missing x a) (haz : φ.Missing z a) (hb : φ.Missing y b)
    (hg : φ.colour g = d) (hj' : φ.colour j' = d)
    (hj : φ.colour j = b) (hg' : φ.colour g' = b) : False := by
  classical
  have hab : a ≠ b := fun h => ha g' (hg'.trans h.symm)
  have had : a ≠ d := fun h => ha g (hg.trans h.symm)
  have hdb : d ≠ b := fun h => φ.proper g g' huv (hg.trans (h.trans hg'.symm))
  let S : Set V := {x,u,z,v}
  have slots : ∀ w ∈ S, ∀ c : Fin 7, c = d ∨ c = b →
      φ.Missing w c ∨ ∃ r ∈ S, ∃ l : (FanRoot G x y).Adj w r, φ.colour l = c := by
    intro w hw c hc'
    have hw' : w = x ∨ w = u ∨ w = z ∨ w = v := by simpa [S] using hw
    rcases hw' with rfl|rfl|rfl|rfl
    · rcases hc' with rfl|rfl
      · exact .inr ⟨u,by simp [S],g,hg⟩
      · exact .inr ⟨v,by simp [S],g',hg'⟩
    · rcases hc' with rfl|rfl
      · exact .inr ⟨x,by simp [S],g.symm,(φ.symmetric g.symm).trans hg⟩
      · exact .inr ⟨z,by simp [S],j,hj⟩
    · rcases hc' with rfl|rfl
      · exact .inr ⟨v,by simp [S],j'.symm,(φ.symmetric j'.symm).trans hj'⟩
      · exact .inr ⟨u,by simp [S],j.symm,(φ.symmetric j.symm).trans hj⟩
    · rcases hc' with rfl|rfl
      · exact .inr ⟨z,by simp [S],j',hj'⟩
      · exact .inr ⟨x,by simp [S],g'.symm,(φ.symmetric g'.symm).trans hg'⟩
  have closed (w : V) (h : (φ.twoColour d b).Reachable x w) : w ∈ S :=
    Main7A2.NearOrbit.reachable_of_closed_slots φ d b S slots (by simp [S]) h
  have hyout : ¬ (φ.twoColour d b).Reachable x y := by
    intro h
    have hh := closed y h
    simpa [S,e.ne.symm,hyz,hyu,hyv] using hh
  have hzreach : (φ.twoColour d b).Reachable x z :=
    (show (φ.twoColour d b).Adj x u from ⟨g,.inl hg⟩).reachable.trans
      (show (φ.twoColour d b).Adj u z from ⟨j,.inr hj⟩).reachable
  let ψ := φ.kempeSwap d b x
  have ha' : ψ.Missing x a :=
    (φ.missing_kempeSwap d b a x x SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne had hab]; exact ha)
  have haz' : ψ.Missing z a :=
    (φ.missing_kempeSwap d b a x z hzreach).2
      (by rw [Equiv.swap_apply_of_ne_of_ne had hab]; exact haz)
  have hb' : ψ.Missing y b :=
    (φ.missing_kempeSwap_of_not_reachable d b b x y hyout).2 hb
  have hgnew : ψ.colour g = b := by
    rw [show ψ.colour g = Equiv.swap d b (φ.colour g) from
      φ.kempeSwap_colour_of_reachable d b g SimpleGraph.Reachable.rfl,hg]
    simp
  have hjnew : ψ.colour j'.symm = b := by
    rw [show ψ.colour j'.symm = Equiv.swap d b (φ.colour j'.symm) from
      φ.kempeSwap_colour_of_reachable d b j'.symm hzreach,
      φ.symmetric j'.symm,hj']
    simp
  have hX (w : V) (h : (φ.twoColour a b).Adj x w) : w = v := by
    obtain ⟨l,hl | hl⟩ := h
    · exact False.elim (ha l hl)
    · by_contra hn
      exact φ.proper l g' hn (hl.trans hg'.symm)
  have hZ (w : V) (h : (φ.twoColour a b).Adj z w) : w = u := by
    obtain ⟨l,hl | hl⟩ := h
    · exact False.elim (haz l hl)
    · by_contra hn
      exact φ.proper l j.symm hn (hl.trans ((φ.symmetric j.symm).trans hj).symm)
  let T := Equiv.swap x z
  have hTx : T x = z := Equiv.swap_apply_left x z
  have hTz : T z = x := Equiv.swap_apply_right x z
  have hTu : T u = u := Equiv.swap_apply_of_ne_of_ne g.ne.symm j.ne
  have hTv : T v = v := Equiv.swap_apply_of_ne_of_ne g'.ne.symm j'.ne
  have hTy : T y = y := Equiv.swap_apply_of_ne_of_ne e.ne.symm hyz
  have hstep {s t : V} (h : (φ.twoColour a b).Adj s t) :
      (ψ.twoColour a b).Adj (T s) (T t) := by
    by_cases hsx : s = x
    · subst s
      have ht := hX t h
      subst t
      rw [hTx,hTv]
      exact ⟨j'.symm,.inr hjnew⟩
    by_cases hsz : s = z
    · subst s
      have ht := hZ t h
      subst t
      rw [hTz,hTu]
      exact ⟨g,.inr hgnew⟩
    by_cases htx : t = x
    · subst t
      have hs := hX s h.symm
      subst s
      rw [hTv,hTx]
      exact (show (ψ.twoColour a b).Adj z v from ⟨j'.symm,.inr hjnew⟩).symm
    by_cases htz : t = z
    · subst t
      have hs := hZ s h.symm
      subst s
      rw [hTu,hTz]
      exact (show (ψ.twoColour a b).Adj x u from ⟨g,.inr hgnew⟩).symm
    have hsT : T s = s := Equiv.swap_apply_of_ne_of_ne hsx hsz
    have htT : T t = t := Equiv.swap_apply_of_ne_of_ne htx htz
    rw [hsT,htT]
    obtain ⟨l,hl | hl⟩ := h
    · have hfix : ψ.colour l = a := by
        by_cases hr : (φ.twoColour d b).Reachable x s
        · rw [show ψ.colour l = Equiv.swap d b (φ.colour l) from
            φ.kempeSwap_colour_of_reachable d b l hr,hl,Equiv.swap_apply_of_ne_of_ne had hab]
        · exact (φ.kempeSwap_colour_of_not_reachable d b l hr).trans hl
      exact ⟨l,.inl hfix⟩
    · have hout : ¬ (φ.twoColour d b).Reachable x s := by
        intro hr
        have hs := closed s hr
        have hs' : s = x ∨ s = u ∨ s = z ∨ s = v := by simpa [S] using hs
        rcases hs' with he|he|he|he
        · exact hsx he
        · subst s
          exact φ.proper l j htz (hl.trans hj.symm)
        · exact hsz he
        · subst s
          exact φ.proper l g'.symm htx (hl.trans ((φ.symmetric g'.symm).trans hg').symm)
      exact ⟨l,.inr ((φ.kempeSwap_colour_of_not_reachable d b l hout).trans hl)⟩
  have hroot := φ.reachable_missing_of_uncolourable hc.no_seven_colour a b ha hb
  have hp := ((φ.twoColour a b).reachable_iff_reflTransGen x y).1 hroot
  have hmap_all (w : V) (hh : Relation.ReflTransGen (φ.twoColour a b).Adj x w) :
      Relation.ReflTransGen (ψ.twoColour a b).Adj (T x) (T w) := by
    induction hh with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (hstep h)
  have hmap := hmap_all y hp
  rw [hTx,hTy] at hmap
  have hnew := ((ψ.twoColour a b).reachable_iff_reflTransGen z y).2 hmap
  exact (five_six_exterior_outside_swap hc e ψ hxz.symm hyz.symm ha' hb' (.inl haz')).2 hnew

/-- The real rooted double triangle is excluded, by a normalized
closed alternating square followed by the endpoint interchange. -/
theorem rooted_double_quartic_triangle_impossible (hc : SevenCritical G)
    (e : G.Adj x y) (dx : G.degree x = 7) (dy : G.degree y = 4)
    (hyz : y ≠ z) (hyu : y ≠ u) (hyv : y ≠ v) (dz : G.degree z ≤ 4) (huv : u ≠ v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj x z)
    (g : (FanRoot G x y).Adj x u) (j : (FanRoot G x y).Adj u z)
    (g' : (FanRoot G x y).Adj x v) (j' : (FanRoot G x y).Adj v z) : False := by
  classical
  have hcard := φ.degree_add_fanMissing e x
  simp only [dx,true_or,ite_true] at hcard
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ x).card by omega)
  obtain ⟨ψ,_,hax,haz,hg,hj⟩ := double_triangle_square_normalize hc e dx dy hyz hyu hyv dz huv
    φ f g j g' j' (mem_filter.mp ha).2
  obtain ⟨c,d,_,hpal,hf,h⟩ := r49c_double_triangle_colours hc e dx dy hyz hyu hyv dz huv
    ψ f g j g' j'
  rcases h with h|h
  · let b := ψ.colour g'
    have hb : ψ.Missing y b := by
      by_contra hn
      exact h.2.2.2 (mem_filter.mpr ⟨mem_univ _,fun hm => hm g' rfl,hn⟩)
    exact alternating_square_same_vacancy_impossible hc e f.ne hyz hyu hyv huv
      ψ g j g' j' hax haz hb h.1 h.2.1 hj rfl
  · let b := ψ.colour g
    have hb : ψ.Missing y b := by
      by_contra hn
      exact h.2.2.2 (mem_filter.mpr ⟨mem_univ _,fun hm => hm g rfl,hn⟩)
    exact alternating_square_same_vacancy_impossible hc e f.ne hyz hyv hyu huv.symm
      ψ g' j' g j hax haz hb h.1 h.2.1 hg.symm rfl

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.alternating_square_same_vacancy_impossible
#print axioms Main7A2.Lean1R143.rooted_double_quartic_triangle_impossible
