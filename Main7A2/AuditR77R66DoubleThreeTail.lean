import Main7A2.AuditR77R66SingleFiveClosed
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r77_cubic_full_six_sum (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) {v : V} (hv : v ∈ privateCubicSupports G) :
    neighboursIn G (degreeClass G 7) v + neighboursIn G (degreeClass G 6) v = 6 := by
  classical
  obtain ⟨hv7,x,hx,e⟩ := r76_private_cubic_owner hv
  have h3u := r35c_private_cubic_incidence G hc hS v hv7
  have h3l : 1 ≤ neighboursIn G (degreeClass G 3) v := by
    have h := (mem_filter.mp (mem_sdiff.mp hv).1).2
    omega
  have h5 : neighboursIn G (FiveVertices G) v = 0 := by
    rw [r35c_neighboursIn_card]
    have he : (FiveVertices G).filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hu5 := (mem_filter.mp (mem_filter.mp hu).1).2
      have h := r68_cubic_neighbour_private hc hS hx e
      have hm := (mem_lowHits G v u).2 ⟨(mem_filter.mp hu).2,by omega⟩
      rw [h,mem_singleton] at hm
      rw [hm] at hu5
      omega
    simp [he]
  have hd := r77_degree_partition hc hS h4 v
  omega

theorem r77_cubic_rest_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4)
    (hg : (degreeClass G 3).card = 1) :
    edgesBetween G (privateCubicSupports G) (degreeClass G 7 \ privateCubicSupports G) +
      edgesBetween G (privateCubicSupports G) (degreeClass G 6) ≥ 12 := by
  classical
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let R := Q \ L
  let W := degreeClass G 6
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero,hg] at hL
  change L.card = 3 at hL
  have hsub : L ⊆ Q := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hp (v : V) (hv : v ∈ L) :
      (4:ℤ) ≤ neighboursIn G R v + neighboursIn G W v := by
    have h := r77_cubic_full_six_sum hc hS h4 hv
    change neighboursIn G Q v + neighboursIn G W v = 6 at h
    have hL' := r77_nin_self_le (G := G) L hv
    have he := neighboursIn_sdiff_add G hsub v
    change neighboursIn G R v + neighboursIn G L v = neighboursIn G Q v at he
    omega
  have hs := sum_le_sum (s := L) hp
  rw [sum_add_distrib] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  change (L.card:ℤ)*4 ≤ edgesBetween G L R + edgesBetween G L W at hs
  change edgesBetween G L R + edgesBetween G L W ≥ 12
  omega

theorem r77_free_cubic_cap (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hg : (degreeClass G 3).card = 1) :
    edgesBetween G (privateCubicSupports G) (degreeClass G 6) ≤
      1+3*(((degreeClass G 6) \ RigidSix G).card:ℤ) := by
  classical
  let L := privateCubicSupports G
  let W := degreeClass G 6
  let Wr := RigidSix G
  let W0 := W \ Wr
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero,hg] at hL
  change L.card = 3 at hL
  have hrig := r75_rigid_cubic_edges_le hc hS
  change edgesBetween G L Wr ≤ ((degreeClass G 3).card:ℤ) at hrig
  have h0 : edgesBetween G W0 L ≤ 3*(W0.card:ℤ) := by
    unfold edgesBetween
    have hh := sum_le_sum (s := W0) (fun v _ => r77_nin_le_card (G := G) L v)
    rw [hL] at hh
    simpa [mul_comm] using hh
  have he := r76_edgesBetween_sdiff_add (G := G) (show Wr ⊆ W from filter_subset _ _) L
  change edgesBetween G W0 L + edgesBetween G Wr L = edgesBetween G W L at he
  rw [edgesBetween_comm G Wr L,edgesBetween_comm G W L] at he
  change edgesBetween G L W ≤ 1+3*(W0.card:ℤ)
  omega

/-- The terminal computation of Appendix P. Even five distinct marks
suffice (the paper obtains six via triple-six exclusivity).
The missing structural exclusivity is deliberately an explicit
premise, not an axiom or a claimed closure of all two-owner cases. -/
theorem r77_double_three_six_tail (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4)
    (ha : (FiveVertices G).card = 2)
    (hfull : ∀ a ∈ FiveVertices G, (fullNeighbours G a).card = 2)
    (hm : 5 ≤ (MarkedSix G).card) (hg : 0 < (degreeClass G 3).card) :
    False := by
  classical
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let R := Q \ L
  let W := degreeClass G 6
  let Wr := RigidSix G
  let W0 := W \ Wr
  obtain ⟨a,haA⟩ := card_pos.mp (show 0 < (FiveVertices G).card by omega)
  have hz := r43c_ordinary_five_clean_le_one G hc hS (mem_filter.mp haA).2
  have hR := r77_rest_card hc hS h4
  change R.card = (FiveVertices G).card + 2 at hR
  have hR4 : R.card = 4 := by omega
  have hp (v : V) (hv : v ∈ FiveVertices G) : neighboursIn G R v = 2 := by
    have hsub := r77_five_full_in_rest hc hS (mem_filter.mp hv).2
    have he : R.filter (G.Adj v) = fullNeighbours G v := by
      ext u
      constructor
      · intro hu
        exact (mem_fullNeighbours G v u).2 ⟨(mem_filter.mp hu).2,
          (mem_degreeClass G u 7).1 (mem_sdiff.mp (mem_filter.mp hu).1).1⟩
      · intro hu
        exact mem_filter.mpr ⟨hsub hu,(mem_fullNeighbours G v u).1 hu |>.1⟩
    rw [r35c_neighboursIn_card,he,hfull v hv]
    norm_num
  have hA : edgesBetween G R (FiveVertices G) = 4 := by
    rw [edgesBetween_comm G R (FiveVertices G)]
    unfold edgesBetween
    calc
      _ = ∑ _ ∈ FiveVertices G, (2:ℤ) := sum_congr rfl hp
      _ = _ := by simp [ha]
  have hir := r77_rigid_full_lower (G := G) hc
  have hsub := card_le_card (r77_marked_subset_rigid (G := G))
  change 2*(Wr.card:ℤ) + ((MarkedSix G).card:ℤ) ≤ edgesBetween G Wr Q at hir
  change (MarkedSix G).card ≤ Wr.card at hsub
  have h15 : 15 ≤ edgesBetween G Wr Q := by omega
  have hd := r77_rest_degree_identity hc hS h4
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W +
    edgesBetween G R R + edgesBetween G R (FiveVertices G) = 7*(R.card:ℤ) at hd
  have hcan := r76_r66_rigid_cancellation hc hS hz
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W ≥
    6*((degreeClass G 3).card:ℤ) + edgesBetween G Wr Q + edgesBetween G W0 R at hcan
  have hrr := r77_edges_nonneg (G := G) R R
  have h0 := r77_edges_nonneg (G := G) W0 R
  have hg1 : (degreeClass G 3).card = 1 := by omega
  have hl := r77_cubic_rest_lower hc hS h4 hg1
  change edgesBetween G L R + edgesBetween G L W ≥ 12 at hl
  have hq := r77_free_cubic_cap hc hS hg1
  change edgesBetween G L W ≤ 1+3*(W0.card:ℤ) at hq
  have hI := r77_six_full_split (G := G) hc
  change edgesBetween G W Q = edgesBetween G Wr Q + 6*(W0.card:ℤ) at hI
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r77_cubic_full_six_sum
#print axioms Main7A2.AuditSpecial.r77_cubic_rest_lower
#print axioms Main7A2.AuditSpecial.r77_free_cubic_cap
#print axioms Main7A2.AuditSpecial.r77_double_three_six_tail
