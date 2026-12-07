import Main7A2.AuditR76R66RigidCancellation
import Main7A2.R51CExactOrdinaryProfile
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r77_nin_le_card (A : Finset V) (v : V) :
    neighboursIn G A v ≤ (A.card:ℤ) := by
  rw [r35c_neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset (G.Adj v) A)

theorem r77_nin_self_le (A : Finset V) {v : V} (hv : v ∈ A) :
    neighboursIn G A v + 1 ≤ (A.card:ℤ) := by
  classical
  have hsub : A.filter (G.Adj v) ⊆ A.erase v := by
    intro u hu
    exact mem_erase.mpr ⟨(mem_filter.mp hu).2.ne.symm,(mem_filter.mp hu).1⟩
  have h := card_le_card hsub
  have h' := card_erase_add_one hv
  rw [r35c_neighboursIn_card]
  omega

theorem r77_edges_nonneg (A B : Finset V) : 0 ≤ edgesBetween G A B := by
  unfold edgesBetween
  apply sum_nonneg
  intro v hv
  rw [r35c_neighboursIn_card]
  positivity

/-- All degree classes are accounted for when there are no quartics. -/
theorem r77_degree_partition (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) (v : V) :
    neighboursIn G (degreeClass G 3) v +
    neighboursIn G (FiveVertices G) v +
    neighboursIn G (degreeClass G 6) v +
    neighboursIn G (degreeClass G 7) v = (G.degree v:ℤ) := by
  classical
  rw [← neighboursIn_univ G v]
  unfold neighboursIn degreeClass FiveVertices
  simp_rw [sum_filter]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have hlo := r68_ordinary_min_degree hc hS u
  have hhi := hc.max_degree_le u
  have hne := h4 u
  have hd : G.degree u = 3 ∨ G.degree u = 5 ∨ G.degree u = 6 ∨ G.degree u = 7 := by omega
  rcases hd with h | h | h | h <;> simp [h] <;> split_ifs <;> simp_all

theorem r77_rest_no_cubic {v : V} (hS : defectSum G ≤ 2)
    (hc : SevenCritical G)
    (hv : v ∈ degreeClass G 7 \ privateCubicSupports G) :
    neighboursIn G (degreeClass G 3) v = 0 := by
  classical
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 3).filter (G.Adj v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hpos := card_pos.mpr (show ((degreeClass G 3).filter (G.Adj v)).Nonempty from ⟨x,hx⟩)
    apply (mem_sdiff.mp hv).2
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hv).1,?_⟩,?_⟩
    · rw [r35c_neighboursIn_card]
      omega
    · rw [r67_C_empty_low_excess hc hS]
      simp
  simp [he]

theorem r77_nonfull_no_cubic (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v < 7) :
    neighboursIn G (degreeClass G 3) v = 0 := by
  classical
  rw [r35c_neighboursIn_card]
  have he : (degreeClass G 3).filter (G.Adj v) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := r68_cubic_neighbours_full hc hS ((mem_degreeClass G x 3).1 (mem_filter.mp hx).1)
      (mem_filter.mp hx).2.symm
    omega
  simp [he]

theorem r77_rest_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) :
    (degreeClass G 7 \ privateCubicSupports G).card = (FiveVertices G).card + 2 := by
  classical
  have h4e : degreeClass G 4 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact h4 v ((mem_degreeClass G v 4).1 hv)
  have hq := r51c_full_degree_count G hc hS
  rw [h4e,card_empty] at hq
  have hl := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,Nat.add_zero] at hl
  have hsub : privateCubicSupports G ⊆ degreeClass G 7 :=
    fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  rw [card_sdiff_of_subset hsub]
  omega

/-- The degree identity behind both cubic tails, expressed without
formal surrogate variables. -/
theorem r77_rest_degree_identity (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (h4 : ∀ v, G.degree v ≠ 4) :
    let Q := degreeClass G 7
    let W := degreeClass G 6
    let L := privateCubicSupports G
    let R := Q \ L
    edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W +
      edgesBetween G R R + edgesBetween G R (FiveVertices G) = 7*(R.card:ℤ) := by
  classical
  dsimp only
  let Q := degreeClass G 7
  let W := degreeClass G 6
  let L := privateCubicSupports G
  let R := Q \ L
  have hsub : L ⊆ Q := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hp (v : V) (hv : v ∈ R) :
      neighboursIn G (FiveVertices G) v + neighboursIn G W v + neighboursIn G Q v = 7 := by
    have hd := r77_degree_partition hc hS h4 v
    have h3 := r77_rest_no_cubic hS hc hv
    have h7 := (mem_degreeClass G v 7).1 (mem_sdiff.mp hv).1
    change neighboursIn G (degreeClass G 3) v + neighboursIn G (FiveVertices G) v + neighboursIn G W v + neighboursIn G Q v = (G.degree v:ℤ) at hd
    omega
  have hsum : edgesBetween G R (FiveVertices G) + edgesBetween G R W +
      edgesBetween G R Q = 7*(R.card:ℤ) := by
    unfold edgesBetween
    rw [← sum_add_distrib,← sum_add_distrib]
    calc
      _ = ∑ v ∈ R, (7:ℤ) := sum_congr rfl hp
      _ = _ := by simp [mul_comm]
  have h1 := r76_edgesBetween_sdiff_add (G := G) hsub W
  change edgesBetween G R W + edgesBetween G L W = edgesBetween G Q W at h1
  rw [edgesBetween_comm G Q W] at h1
  have h2 := r76_edgesBetween_sdiff_add (G := G) hsub R
  change edgesBetween G R R + edgesBetween G L R = edgesBetween G Q R at h2
  rw [edgesBetween_comm G Q R] at h2
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W +
    edgesBetween G R R + edgesBetween G R (FiveVertices G) = 7*(R.card:ℤ)
  omega

theorem r77_marked_subset_rigid : MarkedSix G ⊆ RigidSix G := by
  intro s hs
  obtain ⟨hs6,y,hy,e⟩ := mem_filter.mp hs
  exact mem_filter.mpr ⟨hs6,y,by omega,e⟩

theorem r77_rigid_full_lower (hc : SevenCritical G) :
    2*((RigidSix G).card:ℤ) + ((MarkedSix G).card:ℤ) ≤
      edgesBetween G (RigidSix G) (degreeClass G 7) := by
  classical
  let U := RigidSix G
  let M := MarkedSix G
  have hp (v : V) (hv : v ∈ U) :
      2 + (if v ∈ M then (1:ℤ) else 0) ≤ neighboursIn G (degreeClass G 7) v := by
    obtain ⟨_,t,ht,e⟩ := mem_filter.mp hv
    have h := full_count_val G hc e
    by_cases hm : v ∈ M
    · obtain ⟨_,y,hy,f⟩ := mem_filter.mp hm
      have hh := full_count_val G hc f
      rw [if_pos hm]
      omega
    · rw [if_neg hm]
      omega
  have hs := sum_le_sum (s := U) hp
  rw [sum_add_distrib,← sum_filter] at hs
  have he : U.filter (fun v => v ∈ M) = M := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨r77_marked_subset_rigid h,h⟩⟩
  rw [he] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  simpa [edgesBetween,U,M,mul_comm] using hs

theorem r77_free_six_degree (hc : SevenCritical G) {s : V}
    (hs : s ∈ degreeClass G 6 \ RigidSix G) :
    neighboursIn G (degreeClass G 7) s = 6 := by
  classical
  have he : (degreeClass G 7).filter (G.Adj s) = G.neighborFinset s := by
    ext v
    constructor
    · intro hv
      exact (G.mem_neighborFinset s v).2 (mem_filter.mp hv).2
    · intro hv
      have e := (G.mem_neighborFinset s v).1 hv
      have h7 := hc.max_degree_le v
      have hn : ¬ G.degree v < 7 := fun h =>
        (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,v,h,e⟩)
      exact mem_filter.mpr ⟨(mem_degreeClass G v 7).2 (by omega),e⟩
  rw [r35c_neighboursIn_card,he,SimpleGraph.card_neighborFinset_eq_degree,
    (mem_degreeClass G s 6).1 (mem_sdiff.mp hs).1]
  norm_num

theorem r77_six_full_split (hc : SevenCritical G) :
    edgesBetween G (degreeClass G 6) (degreeClass G 7) =
      edgesBetween G (RigidSix G) (degreeClass G 7) +
        6*(((degreeClass G 6) \ RigidSix G).card:ℤ) := by
  classical
  have h := r76_edgesBetween_sdiff_add (G := G)
    (show RigidSix G ⊆ degreeClass G 6 from filter_subset _ _) (degreeClass G 7)
  have hf : edgesBetween G (degreeClass G 6 \ RigidSix G) (degreeClass G 7) =
      6*((degreeClass G 6 \ RigidSix G).card:ℤ) := by
    unfold edgesBetween
    calc
      _ = ∑ _ ∈ degreeClass G 6 \ RigidSix G, (6:ℤ) :=
        sum_congr rfl (fun v hv => r77_free_six_degree hc hv)
      _ = _ := by simp [mul_comm]
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r77_degree_partition
#print axioms Main7A2.AuditSpecial.r77_rest_card
#print axioms Main7A2.AuditSpecial.r77_rest_degree_identity
#print axioms Main7A2.AuditSpecial.r77_rigid_full_lower
#print axioms Main7A2.AuditSpecial.r77_free_six_degree
#print axioms Main7A2.AuditSpecial.r77_six_full_split
