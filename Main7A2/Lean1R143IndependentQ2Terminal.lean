import Main7A2.Lean1R143IndependentQ2Degree
import Main7A2.AuditR97OrdinaryExactBudget
import Main7A2.AuditR110ThreeHigh

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000

namespace Main7A2.Lean1R143
open Main7A2.AuditSpecial Main7A2.AuditSpecial.MarkedBudget
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem q2_large_lowHits_subset_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {w : V} (dw : G.degree w = 7) (h3 : 3 ≤ (lowHits G w).card) :
    lowHits G w ⊆ FiveVertices G := by
  intro z hz
  obtain ⟨e,dz⟩ := (mem_lowHits G w z).1 hz
  have hlo := r68_ordinary_min_degree hc hS z
  have d5 : G.degree z = 5 := by
    by_contra hn
    by_cases d3 : G.degree z = 3
    · have he := r68_cubic_neighbour_private hc hS d3 e.symm
      rw [he,card_singleton] at h3
      omega
    · have d4 : G.degree z = 4 := by omega
      have h := r95_quartic_Q3_closed hc hS d4
        ((mem_fullNeighbours G z w).2 ⟨e.symm,dw⟩)
      omega
  exact mem_filter.mpr ⟨mem_univ _,d5⟩

theorem q2_equality_no_private (hc : SevenCritical G) (hC : clmzC G = ∅)
    {y : V} (dy : G.degree y = 5)
    (hn4 : ∀ v, G.Adj y v → G.degree v ≠ 4)
    (hf : (fullNeighbours G y).card = 4)
    (hm : (MidFiveSlots G y).card = 2)
    (hcharge : clmzCharge G y = 2/3) :
    (GoodFiveSlots G y).card = 2 ∧ PNeighbours G y = ∅ := by
  have hpart := r65_nonsaturated_card hc dy (by omega)
  rw [r68_C_neighbours_empty hC y,card_empty,hf,hm] at hpart
  have hg : (GoodFiveSlots G y).card = 2 := by omega
  have hi := five_weighted_capacity_identity_R42 hc dy hn4
  rw [r68_C_neighbours_empty hC y,card_empty,hf,hm,hg,hcharge] at hi
  have hp : ((PNeighbours G y).card:ℚ) = 0 := by linarith
  exact ⟨hg,card_eq_zero.mp (by exact_mod_cast hp)⟩

/-- Complete independent three-owner q=2 exclusion. The sole profile
input is that each of the three five-vertices sees exactly two triple slots. -/
theorem q2_three_independent_impossible (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hA : (FiveVertices G).card = 3)
    (hind : ∀ x ∈ FiveVertices G, ∀ y ∈ FiveVertices G, ¬ G.Adj x y)
    (hMid : ∀ y ∈ FiveVertices G, (MidFiveSlots G y).card = 2) : False := by
  classical
  let A := FiveVertices G
  let M := MixedOwned G
  have hC := r67_C_empty_low_excess hc hS
  have hn45 (x y : V) (dx : G.degree x = 5) (dy : G.degree y = 4) :
      ¬ G.Adj x y := fun e => r44c_no_tight45 G hc hS dy dx e.symm
  have hno4 (y : V) (hy : y ∈ A) (v : V) (e : G.Adj y v) :
      G.degree v ≠ 4 := fun d => hn45 y v (mem_filter.mp hy).2 d e
  have hno5 (y : V) (hy : y ∈ A) (v : V) (e : G.Adj y v) :
      G.degree v ≠ 5 := fun d => hind y hy v (mem_filter.mpr ⟨mem_univ _,d⟩) e
  have hQ4 (w : V) (dw : G.degree w = 7) : (lowHits G w).card ≠ 4 := by
    intro h
    have hh := card_le_card (q2_large_lowHits_subset_five hc hS dw (by omega))
    omega
  have hbudget := r97_exact_ordinary_budget hc hS
  have hnon : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hnonN : (0:ℚ) ≤ (PrivateQuarticSupports G).card := by positivity
  have hσ : (∑ y ∈ A, clmzCharge G y) ≤ 2 := by
    change (∑ y ∈ FiveVertices G, clmzCharge G y) ≤ 2
    linarith
  have hloc (y : V) (hy : y ∈ A) :=
    q2_owner_charge_bounds hc hC hQ4 (mem_filter.mp hy).2
      (hno4 y hy) (hno5 y hy) (hMid y hy)
  have heq := q2_three_owner_budget_forces_single_six A hA hσ hloc
  have hσeq : (∑ y ∈ A, clmzCharge G y) = 2 := by
    rw [sum_congr rfl (fun y hy => (heq y hy).2)]
    simp [A,hA]
    norm_num
  have hz : (ActualClean G).card = 0 := by
    change (∑ y ∈ FiveVertices G, clmzCharge G y) = 2 at hσeq
    have h : ((ActualClean G).card:ℚ) = 0 := by linarith
    exact_mod_cast h
  have hslots (y : V) (hy : y ∈ A) :=
    q2_equality_no_private hc hC (mem_filter.mp hy).2 (hno4 y hy)
      (heq y hy).1 (hMid y hy) (heq y hy).2
  have htriple (y : V) (hy : y ∈ A) (w : V) (hw : w ∈ MidFiveSlots G y) :
      ∀ z ∈ A, G.Adj z w := by
    have hwF := (mem_filter.mp hw).1
    have dw := ((mem_fullNeighbours G y w).1 hwF).2
    have h3 := (mem_filter.mp hw).2.1
    have hsub := q2_large_lowHits_subset_five hc hS dw (by omega)
    have hE : lowHits G w = A :=
      eq_of_subset_of_card_le hsub (by change (FiveVertices G).card ≤ _; omega)
    intro z hz'
    exact ((mem_lowHits G w z).1 (hE.symm ▸ hz')).1.symm
  have hgood (y : V) (hy : y ∈ A) (w : V) (hw : w ∈ GoodFiveSlots G y) : w ∈ M := by
    have dy := (mem_filter.mp hy).2
    have hwF := (mem_filter.mp hw).1
    obtain ⟨eyw,dw⟩ := (mem_fullNeighbours G y w).1 hwF
    have hsmall := (mem_filter.mp hw).2.1
    have hhit := (mem_lowHits G w y).2 ⟨eyw.symm,by omega⟩
    have hp : 0 < (lowHits G w).card := card_pos.mpr ⟨y,hhit⟩
    have h2 : (lowHits G w).card = 2 := by
      by_contra hn
      have h1 : (lowHits G w).card = 1 := by omega
      have hrec := (five_receiver_iff_one_on_edge hc dy hwF).2 h1
      have hmem : w ∈ PNeighbours G y := mem_filter.mpr ⟨hrec,eyw⟩
      rw [(hslots y hy).2] at hmem
      exact notMem_empty w hmem
    have hj : 0 < neighboursIn G A w := by
      rw [r35c_neighboursIn_card]
      have h := card_pos.mpr (show (A.filter (G.Adj w)).Nonempty from
        ⟨y,mem_filter.mpr ⟨hy,eyw.symm⟩⟩)
      omega
    have hl : 0 ≤ neighboursIn G (Low G) w := by rw [r35c_neighboursIn_card]; positivity
    by_contra hnot
    have hl0 : neighboursIn G (Low G) w = 0 := by
      by_contra hn
      exact hnot (mem_filter.mpr ⟨(mem_degreeClass G w 7).2 dw,hj,by omega⟩)
    have hsplit := lowHits_split (G:=G) w
    change neighboursIn G (FiveVertices G) w > 0 at hj
    have htw : (A.filter (G.Adj w)).card = 2 := by
      have h : neighboursIn G A w = 2 := by change neighboursIn G (FiveVertices G) w = 2; omega
      rw [r35c_neighboursIn_card] at h
      omega
    obtain ⟨z,hz',hzy⟩ := exists_mem_notMem_of_card_lt_card
      (show ({y}:Finset V).card < (A.filter (G.Adj w)).card by rw [htw]; simp)
    have hzA := (mem_filter.mp hz').1
    have ezw := (mem_filter.mp hz').2
    have hzy' : z ≠ y := fun e => hzy (by simp [e])
    let S := (G.neighborFinset y).filter (fun v => G.degree v = 6)
    have hpart := r68_five_six_full_partition hc dy (hno4 y hy) (hno5 y hy)
    have hf := (heq y hy).1
    change (fullNeighbours G y).card + S.card = 5 at hpart
    obtain ⟨s,hs⟩ := card_pos.mp (show 0 < S.card by omega)
    have ds := (mem_filter.mp hs).2
    have eys := (G.mem_neighborFinset y s).1 (mem_filter.mp hs).1
    have dz := (mem_filter.mp hzA).2
    have hzs : z ≠ s := by intro e; rw [e,ds] at dz; omega
    have hcap := ProtectedRouting.three_high_common_bound hc hS eys dy ds hzy' hzs
      (hind y hy z hzA) (by omega : G.degree z ≤ 5)
    obtain ⟨u,v,huv,hUV⟩ := card_eq_two.mp (hMid y hy)
    have hu : u ∈ MidFiveSlots G y := by rw [hUV]; simp
    have hv : v ∈ MidFiveSlots G y := by rw [hUV]; simp
    have huw : u ≠ w := by
      intro e
      have h := (mem_filter.mp hu).2.1
      rw [e] at h
      omega
    have hvw : v ≠ w := by
      intro e
      have h := (mem_filter.mp hv).2.1
      rw [e] at h
      omega
    have hsub : ({u,v,w}:Finset V) ⊆ (fullNeighbours G y).filter (G.Adj z) := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with ht | ht | ht
      · rw [ht]
        exact mem_filter.mpr ⟨(mem_filter.mp hu).1,htriple y hy u hu z hzA⟩
      · rw [ht]
        exact mem_filter.mpr ⟨(mem_filter.mp hv).1,htriple y hy v hv z hzA⟩
      · rw [ht]
        exact mem_filter.mpr ⟨hwF,ezw.symm⟩
    have hcard := card_le_card hsub
    have hthree : ({u,v,w}:Finset V).card = 3 := by simp [huv,huw,hvw]
    omega
  have hrows (y : V) (hy : y ∈ A) : (2:ℚ) ≤ ((M.filter (G.Adj y)).card:ℚ) := by
    have hsub : GoodFiveSlots G y ⊆ M.filter (G.Adj y) := by
      intro w hw
      exact mem_filter.mpr ⟨hgood y hy w hw,((mem_fullNeighbours G y w).1 (mem_filter.mp hw).1).1⟩
    have h := card_le_card hsub
    rw [(hslots y hy).1] at h
    exact_mod_cast h
  have hsum := five_owner_incidence_sum (G:=G) M (fun w hw => by
    have h := (r97_mixed_exact hc hS hw).2.1
    rw [r35c_neighboursIn_card] at h
    omega)
  have h6 := sum_le_sum (s:=A) hrows
  have hconst : (∑ y ∈ A, (2:ℚ)) = 6 := by simp [A,hA]; norm_num
  rw [hconst] at h6
  change 6 ≤ (∑ y ∈ FiveVertices G, ((M.filter (G.Adj y)).card:ℚ)) at h6
  rw [hsum] at h6
  have he : edgesBetween G A A = 0 := by
    unfold edgesBetween
    apply sum_eq_zero
    intro y hy
    rw [r35c_neighboursIn_card]
    have hh : A.filter (G.Adj y) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz'
      exact hind y hy z (mem_filter.mp hz').1 (mem_filter.mp hz').2
    rw [hh,card_empty]
    norm_num
  have hb := r97_exact_marked_budget hc hS
  change edgesBetween G (FiveVertices G) (FiveVertices G) = 0 at he
  rw [hσeq,he,hz,hA] at hb
  have hn := r95_budget_nonneg hc
  have hnQ : (0:ℚ) ≤ (Budget G:ℚ) := by exact_mod_cast hn
  change 6 ≤ ((MixedOwned G).card:ℚ) at h6
  norm_num at hb
  linarith

end Main7A2.Lean1R143
#print axioms Main7A2.Lean1R143.q2_large_lowHits_subset_five
#print axioms Main7A2.Lean1R143.q2_equality_no_private
#print axioms Main7A2.Lean1R143.q2_three_independent_impossible
