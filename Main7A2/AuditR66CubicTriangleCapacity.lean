import Main7A2.AuditR66CubicTriangleLock
open Finset Main7 Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The triangle-end lock also excludes a retained six stem
next to any retained C stem. -/
theorem r66_retained_C_six_impossible (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y w s : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5)
    (hwC : w ∈ clmzC G) (hs : G.degree s = 6) (hsx : s ≠ x)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (f : (FanRoot G x y).Adj y w) (l : (FanRoot G x y).Adj y s)
    (hf : φ.colour f ∉ commonPresent φ) (hl : φ.colour l ∉ commonPresent φ) : False := by
  classical
  obtain ⟨z,a,hz,ha,ezw,_⟩ := h5 w hwC
  have hcount := r66_C_retained_y_missing_count hc hz2 e hx hy hwC hz ezw φ f hf
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ y ∩ φ.retainedMissing univ z).card by omega)
  have hmy := (mem_filter.mp (mem_inter.mp hm).1).2
  have hmz := (mem_filter.mp (mem_inter.mp hm).2).2
  obtain ⟨c,hc'⟩ := six_missing_singleton e hs hsx l.ne.symm φ
  have hsc : φ.Missing s c := (mem_filter.mp (show c ∈ φ.retainedMissing univ s by rw [hc']; simp)).2
  have hcR := five_six_retained_six_missing hc e hx hy hs hsx φ l hl hsc
  have hmout : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.2 hmy
  have hsm : ¬ φ.Missing s m := fun h => hmout (five_six_retained_six_missing hc e hx hy hs hsx φ l hl h)
  have hyz : y ≠ z := by intro h; rw [h,hz] at hy; omega
  have hsz : s ≠ z := by intro h; rw [h,hz] at hs; omega
  exact φ.three_kempe_ends_separate l.ne hyz hsz
    (NearOrbit.endpoint_of_missing_present φ hmy (mem_filter.mp hcR).2.2)
    (NearOrbit.endpoint_of_present_missing φ hsm hsc)
    (NearOrbit.endpoint_of_missing_present φ hmz (r66_C_retained_present hc hz2 e hx hy hwC hz ezw φ f hf c hcR))
    (five_six_retained_six_link hc e hx hy hs hsx φ l hl c m hsc hmout (hmy l) (.inr rfl) hmy).symm
    (r66_C_retained_link hc hz2 e hx hy hwC hz ezw φ f hf hcR hmy hmz).symm

/-- At most one C stem can be retained, and at most two use
common colours. Thus no five vertex with a six neighbour owns four C. -/
theorem r66_C_owner_le_three_of_six (hc : SevenCritical G)
    (h5 : AllC5 G) (hz2 : (ActualClean G).card = 2)
    {x y : V} (e : G.Adj x y) (hx : G.degree x = 6) (hy : G.degree y = 5) :
    (CNeighbours G y).card ≤ 3 := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  let C := CNeighbours G y
  have stem (w : V) (hw : w ∈ C) : (FanRoot G x y).Adj y w := by
    obtain ⟨hwC,eyw⟩ := mem_filter.mp hw
    have hw7 := ((mem_clmzC G w).1 hwC).1
    have hwx : w ≠ x := by intro h; rw [h,hx] at hw7; omega
    exact (fanRoot_adj_of_ne eyw.symm hwx eyw.ne.symm).symm
  let col (w : V) : Fin 7 := if hw : w ∈ C then φ.colour (stem w hw) else 0
  let T := C.filter (fun w => col w ∈ commonPresent φ)
  let U := C.filter (fun w => col w ∉ commonPresent φ)
  have hT : T.card ≤ 2 := by
    have h := card_le_card (show T.image col ⊆ commonPresent φ from by
      intro c hc'; obtain ⟨w,hw,rfl⟩ := mem_image.mp hc'; exact (mem_filter.mp hw).2)
    have he : (T.image col).card = T.card := card_image_of_injOn (by
      intro a ha b hb hab
      have haC := (mem_filter.mp ha).1
      have hbC := (mem_filter.mp hb).1
      by_contra hn
      apply φ.proper (stem a haC) (stem b hbC) hn
      simpa [col,haC,hbC] using hab)
    rw [he] at h
    have hR := commonPresent_card hc e φ
    rw [hx,hy] at hR
    omega
  have hU : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨haC,han⟩ := mem_filter.mp ha
    obtain ⟨hbC,hbn⟩ := mem_filter.mp hb
    by_contra hn
    exact r66_retained_C_pair_impossible hc h5 hz2 e hx hy
      (mem_filter.mp haC).1 (mem_filter.mp hbC).1 hn φ (stem a haC) (stem b hbC)
      (by simpa [col,haC] using han) (by simpa [col,hbC] using hbn)
  have hpart := card_filter_add_card_filter_not (s := C) (fun w => col w ∈ commonPresent φ)
  change T.card + U.card = C.card at hpart
  change C.card ≤ 3
  omega

theorem r66_double_P_no_four_C_owner (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card = 2)
    (he : (clmzC G).card = 2*(ActualFiveReceivers G).card)
    {y : V} (hy : G.degree y = 5) : (CNeighbours G y).card ≤ 2 := by
  classical
  have hs := r65_two_clean_zero_signatures hc hS hz he hy
  dsimp only at hs
  rcases hs with h | h | h
  · omega
  · omega
  have hf := h.1
  obtain ⟨x,hxN,hxF⟩ := exists_mem_notMem_of_card_lt_card
    (show (fullNeighbours G y).card < (G.neighborFinset y).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hy,hf]; decide)
  have e := (G.mem_neighborFinset y x).1 hxN
  obtain ⟨hn4,hn5⟩ := r64_two_clean_no_low_edges_small_gap hc hS hz (by omega) hy
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le x
  have hx4 := hn4 x e
  have hx5 := hn5 x e
  have hx7 : G.degree x ≠ 7 := fun h => hxF ((mem_fullNeighbours G y x).2 ⟨e,h⟩)
  have hx6 : G.degree x = 6 := by omega
  have hb := r66_C_owner_le_three_of_six hc (all_C5_low_excess hc hS) hz e.symm hx6 hy
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r66_retained_C_six_impossible
#print axioms Main7A2.AuditSpecial.r66_C_owner_le_three_of_six
#print axioms Main7A2.AuditSpecial.r66_double_P_no_four_C_owner
