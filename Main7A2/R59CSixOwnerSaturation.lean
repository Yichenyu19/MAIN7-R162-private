import Main7A2.R59CIndependentDichotomy
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An all-full five-star with no saturated support has charge
at least 2/3, by the actual good/mid slot partition. -/
theorem r59c_all_full_no_saturation_margin (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {v : V} (hv : G.degree v = 5)
    (hf : (fullNeighbours G v).card = 5)
    (hns : ∀ w ∈ fullNeighbours G v, (lowHits G w).card ≤ 3)
    (hn4 : ∀ w, G.Adj v w → G.degree w ≠ 4) :
    (2/3:ℚ) ≤ clmzCharge G v := by
  classical
  let F := fullNeighbours G v
  let A := GoodFiveSlots G v
  let B := MidFiveSlots G v
  have hC := r67_C_empty_low_excess hc hS
  have he : A ∪ B = F := by
    ext w
    simp only [A,B,GoodFiveSlots,MidFiveSlots,mem_union,mem_filter]
    constructor
    · tauto
    · intro hw
      have h := hns w hw
      by_cases h2 : (lowHits G w).card ≤ 2
      · exact .inl ⟨hw,h2,by simp [hC]⟩
      · exact .inr ⟨hw,by omega,by simp [hC]⟩
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h := (mem_filter.mp hw).2.1
    have h' := (mem_filter.mp hw').2.1
    omega
  have h := congrArg card he
  rw [card_union_of_disjoint hd] at h
  change A.card+B.card = F.card at h
  have hI := r43c_ordinary_five_identity hc hS hv hn4
  change clmzCharge G v = -1+(F.card:ℚ)/4+(A.card:ℚ)/4+
    (B.card:ℚ)/12+((PNeighbours G v).card:ℚ)/2 at hI
  change F.card = 5 at hf
  have hh : (A.card:ℚ)+B.card = 5 := by exact_mod_cast (show A.card+B.card=5 by omega)
  have hh' : (F.card:ℚ)=5 := by exact_mod_cast hf
  have ha : (0:ℚ) ≤ A.card := by positivity
  have hp : (0:ℚ) ≤ (PNeighbours G v).card := by positivity
  linarith

/-- With six independent owners and at most two six vertices,
there must be an actual saturated full support. -/
theorem r59c_six_owners_saturation (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (ha : (degreeClass G 5).card = 6) (hw : (degreeClass G 6).card ≤ 2) :
    ∃ q ∈ degreeClass G 7, (lowHits G q).card = 4 := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  by_contra hn
  have hn4 (v w : V) (_ : G.Adj v w) : G.degree w ≠ 4 := by
    have := hmin w; omega
  have hn5 (v : V) (hv : v ∈ A) (w : V) (e : G.Adj v w) : G.degree w ≠ 5 :=
    fun h => hind v w ((mem_degreeClass G v 5).1 hv) h e
  have hC := r67_C_empty_low_excess hc hS
  have hns (v : V) (hv : v ∈ A) (q : V) (hq : q ∈ fullNeighbours G v) :
      (lowHits G q).card ≤ 3 := by
    obtain ⟨e,hq7⟩ := (mem_fullNeighbours G v q).1 hq
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hcap := full_lowHits_bound G hc hq7 e.symm
    have hn' : (lowHits G q).card ≠ 4 := fun h => hn ⟨q,(mem_degreeClass G q 7).2 hq7,h⟩
    omega
  have hlo (v : V) (hv : v ∈ A) : (1/3:ℚ) ≤ clmzCharge G v := by
    have hv5 := (mem_degreeClass G v 5).1 hv
    have h := r68_independent_five_charge_levels hc hC hv5 (hn4 v) (hn5 v hv)
    dsimp only at h
    rcases h with h | h | h
    · linarith [r59c_all_full_no_saturation_margin hc hS hv5 h.1 (hns v hv) (hn4 v)]
    · exact h.2
    · linarith [h.2]
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v _ => hnon v)
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  have hA : A.card = 6 := ha
  have heq (v : V) (hv : v ∈ A) : clmzCharge G v = 1/3 := by
    have h := sum_le_sum (s := A.erase v) (fun w hw' => hlo w (mem_erase.mp hw').2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hA] at h
    norm_num at h
    have hsplit := sum_erase_add (f := clmzCharge G) (a := v) A hv
    linarith [hlo v hv]
  have hmarked (v : V) (hv : v ∈ A) : 1 ≤ neighboursIn G W v := by
    have hv5 := (mem_degreeClass G v 5).1 hv
    have hnfull : (fullNeighbours G v).card ≠ 5 := by
      intro hh
      have h := r59c_all_full_no_saturation_margin hc hS hv5 hh (hns v hv) (hn4 v)
      linarith [heq v hv]
    have hp := r68_five_six_full_partition hc hv5 (hn4 v) (hn5 v hv)
    rw [r35c_neighboursIn_card]
    have hW : W.filter (G.Adj v) =
        (G.neighborFinset v).filter (fun w => G.degree w = 6) := by
      ext w
      simp only [W,mem_filter,mem_degreeClass,SimpleGraph.mem_neighborFinset]
      tauto
    rw [hW]
    omega
  have hj := sum_le_sum (s := A) hmarked
  simp only [sum_const,nsmul_eq_mul,mul_one] at hj
  change (A.card:ℤ) ≤ edgesBetween G A W at hj
  obtain ⟨hJ,_,_,hR⟩ := r59c_independent_incidence_bounds hc hS hmin hind
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  change edgesBetween G A W ≤ 2*(R.card:ℤ) at hJ
  change (R.card:ℤ) ≤ W.card at hR
  change W.card ≤ 2 at hw
  omega

end Main7A2
#print axioms Main7A2.r59c_all_full_no_saturation_margin
#print axioms Main7A2.r59c_six_owners_saturation
