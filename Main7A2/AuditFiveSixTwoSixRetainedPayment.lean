import Main7A2.AuditFiveSixMixedCubic
open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem five_two_six_other_full {x y s : V}
    (e : G.Adj x y) (es : G.Adj y s)
    (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (hcount : 3 ≤ (fullNeighbours G y).card) :
    ∀ w, G.Adj y w → w ≠ x → w ≠ s → G.degree w = 7 := by
  classical
  let F := fullNeighbours G y
  have hxF : x ∉ F := fun h => by
    have h7 := ((mem_fullNeighbours G y x).1 h).2
    omega
  have hsF : s ∉ F := fun h => by
    have h7 := ((mem_fullNeighbours G y s).1 h).2
    omega
  have hxs : x ∉ insert s F := by simp [hsx.symm,hxF]
  have hsub : insert x (insert s F) ⊆ G.neighborFinset y := by
    intro w hw
    simp only [mem_insert] at hw
    rcases hw with h | h | hw
    · subst w
      exact (G.mem_neighborFinset y x).2 e.symm
    · subst w
      exact (G.mem_neighborFinset y s).2 es
    · exact (G.mem_neighborFinset y w).2 ((mem_fullNeighbours G y w).1 hw).1
  have he : insert x (insert s F) = G.neighborFinset y := by
    apply eq_of_subset_of_card_le hsub
    rw [card_insert_of_notMem hxs,card_insert_of_notMem hsF,
      SimpleGraph.card_neighborFinset_eq_degree,hy]
    change 3 ≤ F.card at hcount
    omega
  intro w ew hwx hws
  have hm := (G.mem_neighborFinset y w).2 ew
  rw [← he] at hm
  simp only [mem_insert] at hm
  exact ((mem_fullNeighbours G y w).1 ((hm.resolve_left hwx).resolve_left hws)).2

/-- The entire retained-six branch of the three-full/two-six
five-vertex is paid. The other full support is obtained by
actual root migration, not by combining unrelated tables. -/
theorem five_two_six_retained_payment (hc : SevenCritical G)
    {x y s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (l : (FanRoot G x y).Adj y s)
    (hl : φ.colour l ∉ commonPresent φ)
    (hcount : 3 ≤ (fullNeighbours G y).card) :
    (CNeighbours G y).card / (8:ℚ) + (PNeighbours G y).card / (2:ℚ) ≤
      clmzCharge G y := by
  classical
  by_contra hn
  have hu := lt_of_not_ge hn
  have hkx : φ.Missing x (φ.colour l) := by
    by_contra h
    exact hl (mem_filter.mpr ⟨mem_univ _,h,fun h' => h' l rfl⟩)
  have hxcount := φ.degree_add_fanMissing e x
  simp only [hx,true_or,ite_true] at hxcount
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour l} : Finset (Fin 7)).card < (φ.retainedMissing univ x).card by simp; omega)
  have hmx := (mem_filter.mp hm).2
  have hmk : m ≠ φ.colour l := fun h => hmn (by simp [h])
  have hmy : ¬ φ.Missing y m := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hmx h⟩
  obtain ⟨w,f,hfcol⟩ := φ.exists_colour_of_not_missing hmy
  have hwx : w ≠ x := by
    intro h
    subst w
    exact (fanRoot_adj_iff.mp f).2 (Sym2.eq_swap (a := y) (b := x))
  have hws : w ≠ s := by
    intro h
    subst w
    exact hmk hfcol.symm
  have hf : φ.colour f ∉ commonPresent φ := by
    rw [hfcol]
    exact fun h => (mem_filter.mp h).2.1 hmx
  obtain ⟨a,ha⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsa : φ.Missing s a := by
    have hm' : a ∈ φ.retainedMissing univ s := by rw [ha]; simp
    exact (mem_filter.mp hm').2
  have haR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsa
  obtain ⟨u,j,hjcol⟩ := φ.exists_colour_of_not_missing (mem_filter.mp haR).2.2
  have hux : u ≠ x := by
    intro h
    subst u
    exact (fanRoot_adj_iff.mp j).2 (Sym2.eq_swap (a := y) (b := x))
  have hus : u ≠ s := by
    intro h
    subst u
    exact hsa j.symm ((φ.symmetric j.symm).trans hjcol)
  have hwu : w ≠ u := by
    intro h
    subst u
    exact hf (hjcol.symm ▸ haR)
  have allfull := five_two_six_other_full e (fanRoot_adj_iff.mp l).1 hx hy hs hsx hcount
  have hw := allfull w (fanRoot_adj_iff.mp f).1 hwx hws
  have hud := allfull u (fanRoot_adj_iff.mp j).1 hux hus
  have hwC := five_six_unpaid_retained_full_special hc e hx hy hw hs hsx φ f l hf hl hcount hu
  have hsJ : φ.Missing s (φ.colour j) := hjcol.symm ▸ hsa
  have huC : u ∈ clmzC G := by
    by_contra h
    exact (not_lt_of_ge (five_six_migrated_ordinary_payment hc e hx hy hs hsx hud
      φ l j hl hsJ h hcount)) hu
  obtain ⟨_,z,r,_,ewz,hz,_,_⟩ := (mem_clmzC G w).1 hwC
  obtain ⟨_,t,q,_,eut,ht,_,_⟩ := (mem_clmzC G u).1 huC
  have hxz : x ≠ z := by intro h; rw [h,hz] at hx; omega
  have hxt : x ≠ t := by intro h; rw [h,ht] at hx; omega
  have hst : s ≠ t := by intro h; rw [h,ht] at hs; omega
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hyt : y ≠ t := by intro h; rw [h,ht] at hy; omega
  have g := fanRoot_adj_of_ne ewz hwx f.ne.symm
  have d := fanRoot_adj_of_ne eut hux j.ne.symm
  exact five_six_mixed_cubic_impossible hc e hx hy hs hsx hwx.symm hux.symm hus.symm hws hwu
    hxz hxt hst hyz hyt hz ht φ l f g j d hl hf hsJ

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.five_two_six_other_full
#print axioms Main7A2.AuditSpecial.five_two_six_retained_payment
