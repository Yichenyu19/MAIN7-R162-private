import Main7A2.R64CFourPairedClosed
import Main7A2.AuditR87NearSixClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A saturated support can only touch isolated five owners. -/
theorem r65c_five_owner_no_saturation (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (ha : (degreeClass G 5).card = 5) (hd : (PairedFive G).card = 2)
    {q : V} (hq : G.degree q = 7) : (lowHits G q).card ≤ 3 := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hO := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hO
  change A.card = 5 at ha
  change D.card = 2 at hd
  by_contra hn
  have hsub : lowHits G q ⊆ O := by
    intro v hv
    obtain ⟨ev,hvle⟩ := (mem_lowHits G q v).1 hv
    have hv5 : G.degree v = 5 := by have := hmin v; omega
    refine mem_sdiff.mpr ⟨(mem_degreeClass G v 5).2 hv5,?_⟩
    intro hvD
    obtain ⟨_,u,e,hu⟩ := mem_filter.mp hvD
    have hf : q ∈ fullNeighbours G v := (mem_fullNeighbours G v q).2 ⟨ev.symm,hq⟩
    have h := r64_saturated_five_all_full hc hv5 hf (by omega) u e
    omega
  have hh := card_le_card hsub
  omega

theorem r65c_five_owner_charge_equalities (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hgood : NearGoodFiveFive G)
    (ha : (degreeClass G 5).card = 5) (hd : (PairedFive G).card = 2) :
    (∀ v ∈ PairedFive G, clmzCharge G v = 1/2) ∧
    (∀ v ∈ degreeClass G 5 \ PairedFive G, clmzCharge G v = 1/3) := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hO := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hO
  change A.card = 5 at ha
  change D.card = 2 at hd
  have hO3 : O.card = 3 := by omega
  have hn4 (v w : V) (_ : G.Adj v w) : G.degree w ≠ 4 := by have := hmin w; omega
  have hD (v : V) (hv : v ∈ D) : (1/2:ℚ) ≤ clmzCharge G v := by
    obtain ⟨hvA,w,e,hw⟩ := mem_filter.mp hv
    exact r63c_adjacent_five_half hc hS hmin hgood e.symm hw ((mem_degreeClass G v 5).1 hvA)
  have hOq (v : V) (hv : v ∈ O) : (1/3:ℚ) ≤ clmzCharge G v := by
    obtain ⟨hvA,hvD⟩ := mem_sdiff.mp hv
    have hv5 := (mem_degreeClass G v 5).1 hvA
    have hn5 (w : V) (e : G.Adj v w) : G.degree w ≠ 5 :=
      fun h => hvD (mem_filter.mpr ⟨hvA,w,e,h⟩)
    have h := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) hv5 (hn4 v) hn5
    dsimp only at h
    rcases h with h | h | h
    · have hm := r59c_all_full_no_saturation_margin hc hS hv5 h.1
        (fun w hw => r65c_five_owner_no_saturation hc hmin ha hd ((mem_fullNeighbours G v w).1 hw).2) (hn4 v)
      linarith
    · exact h.2
    · linarith [h.2]
  have hsD := sum_le_sum (s := D) hD
  have hsO := sum_le_sum (s := O) hOq
  simp only [sum_const,nsmul_eq_mul,hd,hO3] at hsD hsO
  norm_num at hsD hsO
  have hsplit := sum_sdiff (f := clmzCharge G) hDA
  change (∑ v ∈ O, clmzCharge G v)+(∑ v ∈ D, clmzCharge G v)=∑ v ∈ A,clmzCharge G v at hsplit
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v := sum_nonneg (fun v _ => hnon v)
  have hz : (0:ℚ) ≤ (ActualClean G).card := by positivity
  constructor
  · intro v hv
    change v ∈ D at hv
    have hh := sum_le_sum (s := D.erase v) (fun u hu => hD u (mem_erase.mp hu).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hd] at hh
    norm_num at hh
    have he := sum_erase_add (f := clmzCharge G) (a := v) D hv
    linarith [hD v hv]
  · intro v hv
    change v ∈ O at hv
    have hh := sum_le_sum (s := O.erase v) (fun u hu => hOq u (mem_erase.mp hu).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hO3] at hh
    norm_num at hh
    have he := sum_erase_add (f := clmzCharge G) (a := v) O hv
    linarith [hOq v hv]

end Main7A2
#print axioms Main7A2.r65c_five_owner_no_saturation
#print axioms Main7A2.r65c_five_owner_charge_equalities
