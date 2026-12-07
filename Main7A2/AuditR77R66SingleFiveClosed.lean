import Main7A2.AuditR77R66TailCounting
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An actual full neighbour of a five-owner cannot be a private
cubic support. -/
theorem r77_five_full_in_rest (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {a : V} (ha : G.degree a = 5) :
    fullNeighbours G a ⊆ degreeClass G 7 \ privateCubicSupports G := by
  classical
  intro v hv
  obtain ⟨e,hv7⟩ := (mem_fullNeighbours G a v).1 hv
  refine mem_sdiff.mpr ⟨(mem_degreeClass G v 7).2 hv7,?_⟩
  intro hL
  obtain ⟨_,x,hx,ex⟩ := r76_private_cubic_owner hL
  have h := r68_cubic_neighbour_private hc hS hx ex
  have hm := (mem_lowHits G v a).2 ⟨e.symm,by omega⟩
  rw [h,mem_singleton] at hm
  rw [hm] at ha
  omega

theorem r77_five_full_count_eq (a : V) :
    neighboursIn G (degreeClass G 7) a = ((fullNeighbours G a).card:ℤ) := by
  classical
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 7).filter (G.Adj a) = fullNeighbours G a := by
    ext v
    rw [mem_filter,mem_degreeClass,mem_fullNeighbours]
    tauto
  rw [he]

theorem r77_rigid_six_internal_cap (hc : SevenCritical G)
    {v : V} (hv : v ∈ RigidSix G) :
    neighboursIn G (degreeClass G 6) v + 1 ≤ ((RigidSix G).card:ℤ) := by
  classical
  have h6 := (mem_degreeClass G v 6).1 (mem_filter.mp hv).1
  have hsub : (degreeClass G 6).filter (G.Adj v) ⊆ (RigidSix G).erase v := by
    intro u hu
    obtain ⟨hu6,e⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨e.ne.symm,mem_filter.mpr ⟨hu6,v,by omega,e.symm⟩⟩
  have h := card_le_card hsub
  have h' := card_erase_add_one hv
  rw [r35c_neighboursIn_card]
  omega

/-- In the single-owner case the two-mark exceptional branch of
Appendix O still contributes eight physical full incidences. -/
theorem r77_single_five_rigid_lower (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) (ha : (FiveVertices G).card = 1)
    (hm : 2 ≤ (MarkedSix G).card) :
    6 + ((MarkedSix G).card:ℤ) ≤ edgesBetween G (RigidSix G) (degreeClass G 7) := by
  classical
  have h := r77_rigid_full_lower (G := G) hc
  by_cases h3 : 3 ≤ (RigidSix G).card
  · omega
  have hsub := card_le_card (r77_marked_subset_rigid (G := G))
  have h2 : (RigidSix G).card = 2 := by omega
  have hM : (MarkedSix G).card = 2 := by omega
  have hp (v : V) (hv : v ∈ RigidSix G) :
      (4:ℤ) ≤ neighboursIn G (degreeClass G 7) v := by
    have hd := r77_degree_partition hc hS h4 v
    have h6 := (mem_degreeClass G v 6).1 (mem_filter.mp hv).1
    have hzero := r77_nonfull_no_cubic hc hS (show G.degree v < 7 by omega)
    have h5 := r77_nin_le_card (G := G) (FiveVertices G) v
    have hW := r77_rigid_six_internal_cap hc hv
    omega
  have hs := sum_le_sum (s := RigidSix G) hp
  simp only [sum_const,nsmul_eq_mul] at hs
  change ((RigidSix G).card:ℤ)*4 ≤ edgesBetween G (RigidSix G) (degreeClass G 7) at hs
  omega

/-- With one cubic and exactly six full vertices each cubic support
has all five other full vertices as neighbours and one six-leg. -/
theorem r77_one_cubic_saturation (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4)
    (hg : (degreeClass G 3).card = 1) (ha : (FiveVertices G).card = 1) :
    let L := privateCubicSupports G
    let Q := degreeClass G 7
    let W := degreeClass G 6
    let R := Q \ L
    edgesBetween G L W = 3 ∧ edgesBetween G L R = 9 := by
  classical
  dsimp only
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let W := degreeClass G 6
  let R := Q \ L
  have hL := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero,hg] at hL
  change L.card = 3 at hL
  have hsub : L ⊆ Q := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hR := r77_rest_card hc hS h4
  change R.card = (FiveVertices G).card + 2 at hR
  have hQ : Q.card = 6 := by
    have hh := card_sdiff_of_subset hsub
    change R.card = Q.card - L.card at hh
    have hle := card_le_card hsub
    omega
  have hp (v : V) (hv : v ∈ L) :
      neighboursIn G W v = 1 ∧ neighboursIn G R v = 3 := by
    obtain ⟨hv7,x,hx,e⟩ := r76_private_cubic_owner hv
    have hF := full_count_val G hc e.symm
    change 8 ≤ (G.degree x:ℤ) + neighboursIn G Q v at hF
    have hFu := r77_nin_self_le (G := G) Q (hsub hv)
    have hLu := r77_nin_self_le (G := G) L hv
    have hRu := r77_nin_le_card (G := G) R v
    have hpart := neighboursIn_sdiff_add G hsub v
    change neighboursIn G R v + neighboursIn G L v = neighboursIn G Q v at hpart
    have h3u := r77_nin_le_card (G := G) (degreeClass G 3) v
    have h3l : 1 ≤ neighboursIn G (degreeClass G 3) v :=
      (mem_filter.mp (mem_sdiff.mp hv).1).2 |> fun h => by omega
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
    change neighboursIn G (degreeClass G 3) v + neighboursIn G (FiveVertices G) v +
      neighboursIn G W v + neighboursIn G Q v = (G.degree v:ℤ) at hd
    omega
  constructor
  · unfold edgesBetween
    calc
      _ = ∑ _ ∈ L, (1:ℤ) := sum_congr rfl (fun v hv => (hp v hv).1)
      _ = _ := by simp [hL]
  · unfold edgesBetween
    calc
      _ = ∑ _ ∈ L, (3:ℤ) := sum_congr rfl (fun v hv => (hp v hv).2)
      _ = _ := by simp [hL]

/-- Complete R66 Appendix O single-five case, without assuming the
author's stated 2/3-six profile: it follows from the exact full count. -/
theorem r77_single_five_no_quartic_closed (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (h4 : ∀ v, G.degree v ≠ 4)
    (ha : (FiveVertices G).card = 1) (hg : 0 < (degreeClass G 3).card) :
    False := by
  classical
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let W := degreeClass G 6
  let R := Q \ L
  let Wr := RigidSix G
  let M := MarkedSix G
  let W0 := W \ Wr
  obtain ⟨a,ha'⟩ := card_eq_one.mp ha
  have ha5 : G.degree a = 5 := by
    have h : a ∈ FiveVertices G := by rw [ha']; simp
    exact (mem_filter.mp h).2
  have only (v : V) (hv : G.degree v = 5) : v = a := by
    have h : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [ha',mem_singleton] at h
    exact h
  have hz := r43c_ordinary_five_clean_le_one G hc hS ha5
  have hR := r77_rest_card hc hS h4
  change R.card = (FiveVertices G).card + 2 at hR
  have hR3 : R.card = 3 := by omega
  have hsub := r77_five_full_in_rest hc hS ha5
  have hFle := card_le_card hsub
  change (fullNeighbours G a).card ≤ R.card at hFle
  have hFge := five_full_count_ge_two_R41 hc ha5
  have hpart := r68_five_six_full_partition hc ha5 (fun v _ => h4 v)
    (fun v e h => e.ne (only v h).symm)
  have hM : M = (G.neighborFinset a).filter (fun v => G.degree v = 6) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv6,y,hy,e⟩ := mem_filter.mp hv
      have he := only y hy
      subst y
      exact mem_filter.mpr ⟨(G.mem_neighborFinset a v).2 e.symm,(mem_degreeClass G v 6).1 hv6⟩
    · intro hv
      obtain ⟨hvN,hv6⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨(mem_degreeClass G v 6).2 hv6,a,ha5,(G.mem_neighborFinset a v).1 hvN |>.symm⟩
  rw [← hM] at hpart
  have hm : 2 ≤ M.card := by omega
  have hir := r77_single_five_rigid_lower hc hS h4 ha hm
  change 6 + (M.card:ℤ) ≤ edgesBetween G Wr Q at hir
  have hAF : edgesBetween G R (FiveVertices G) = ((fullNeighbours G a).card:ℤ) := by
    rw [edgesBetween_comm G R (FiveVertices G),ha']
    unfold edgesBetween
    rw [sum_singleton,r35c_neighboursIn_card]
    have he : R.filter (G.Adj a) = fullNeighbours G a := by
      ext v
      constructor
      · intro h
        exact (mem_fullNeighbours G a v).2 ⟨(mem_filter.mp h).2,(mem_degreeClass G v 7).1 (mem_sdiff.mp (mem_filter.mp h).1).1⟩
      · intro h
        exact mem_filter.mpr ⟨hsub h,(mem_fullNeighbours G a v).1 h |>.1⟩
    rw [he]
  have hdeg := r77_rest_degree_identity hc hS h4
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W +
    edgesBetween G R R + edgesBetween G R (FiveVertices G) = 7*(R.card:ℤ) at hdeg
  have hcan := r76_r66_rigid_cancellation hc hS hz
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W ≥
    6*((degreeClass G 3).card:ℤ) + edgesBetween G Wr Q + edgesBetween G W0 R at hcan
  have hrr := r77_edges_nonneg (G := G) R R
  have h0 := r77_edges_nonneg (G := G) W0 R
  have hg1 : (degreeClass G 3).card = 1 := by omega
  obtain ⟨hq,he⟩ := r77_one_cubic_saturation hc hS h4 hg1 ha
  change edgesBetween G L W = 3 at hq
  change edgesBetween G L R = 9 at he
  have hrig := r75_rigid_cubic_edges_le hc hS
  change edgesBetween G L Wr ≤ ((degreeClass G 3).card:ℤ) at hrig
  have hsplit := r76_edgesBetween_sdiff_add (G := G)
    (show Wr ⊆ W from filter_subset _ _) L
  change edgesBetween G W0 L + edgesBetween G Wr L = edgesBetween G W L at hsplit
  rw [edgesBetween_comm G Wr L,edgesBetween_comm G W L] at hsplit
  have hf : 0 < W0.card := by
    by_contra hn
    have hempty : W0 = ∅ := card_eq_zero.mp (by omega)
    have hzero : edgesBetween G W0 L = 0 := by simp [hempty,edgesBetween]
    omega
  have hI := r77_six_full_split (G := G) hc
  change edgesBetween G W Q = edgesBetween G Wr Q + 6*(W0.card:ℤ) at hI
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r77_single_five_rigid_lower
#print axioms Main7A2.AuditSpecial.r77_one_cubic_saturation
#print axioms Main7A2.AuditSpecial.r77_single_five_no_quartic_closed
