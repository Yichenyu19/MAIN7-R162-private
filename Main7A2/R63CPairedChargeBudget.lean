import Main7A2.R63CAdjacentGoodGate
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every actual five-owner marked by a five-five edge pays at least
one half; isolated owners pay at least one quarter. -/
def PairedFive (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (degreeClass G 5).filter (fun v => ∃ w, G.Adj v w ∧ G.degree w = 5)

theorem r63c_paired_charge_budget (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G) :
    (degreeClass G 5).card + (PairedFive G).card + 4*(ActualClean G).card ≤ 8 ∧
    ((degreeClass G 5).card + (PairedFive G).card + 4*(ActualClean G).card = 8 →
      ∀ v ∈ degreeClass G 5 \ PairedFive G, clmzCharge G v = 1/4) := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hO := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hO
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hFive] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 : 0 ≤ ∑ v ∈ degreeClass G 4, clmzCharge G v :=
    sum_nonneg (fun v _ => hnon v)
  have hD (v : V) (hv : v ∈ D) : (1/2:ℚ) ≤ clmzCharge G v := by
    obtain ⟨hvA,w,e,hw⟩ := mem_filter.mp hv
    exact r63c_adjacent_five_half hc hS hmin hgood e.symm hw ((mem_degreeClass G v 5).1 hvA)
  have hOq (v : V) (hv : v ∈ O) : (1/4:ℚ) ≤ clmzCharge G v := by
    obtain ⟨hvA,hvD⟩ := mem_sdiff.mp hv
    exact r43c_ordinary_five_quarter hc hS ((mem_degreeClass G v 5).1 hvA)
      (fun w e h => hvD (mem_filter.mpr ⟨hvA,w,e,h⟩))
  have hsd := sum_le_sum (s := D) hD
  have hso := sum_le_sum (s := O) hOq
  simp only [sum_const,nsmul_eq_mul] at hsd hso
  have hsplit := sum_sdiff (f := clmzCharge G) hDA
  change (∑ v ∈ O, clmzCharge G v) + (∑ v ∈ D, clmzCharge G v) =
    ∑ v ∈ A, clmzCharge G v at hsplit
  have hOcast : (O.card:ℚ)+D.card=A.card := by exact_mod_cast hO
  have hbound : (A.card:ℚ)+D.card+4*(ActualClean G).card ≤ 8 := by linarith
  refine ⟨by exact_mod_cast hbound,?_⟩
  intro he v hv
  change v ∈ O at hv
  have heq : (A.card:ℚ)+D.card+4*(ActualClean G).card=8 := by exact_mod_cast he
  have hs := sum_le_sum (s := O.erase v) (fun u hu => hOq u (mem_erase.mp hu).2)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv] at hs
  have hp := card_pos.mpr (show O.Nonempty from ⟨v,hv⟩)
  rw [Nat.cast_sub (by omega : 1 ≤ O.card)] at hs
  norm_num at hs
  have hsplit' := sum_erase_add (f := clmzCharge G) (a := v) O hv
  linarith [hOq v hv]

/-- The adjacent branch has at most five owners. The six-owner
equality produces four identical saturated five-stars, forbidden
by the already verified K4,5 theorem. -/
theorem r63c_adjacent_five_count_le_five (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {x y : V} (exy : G.Adj x y) (hx : G.degree x = 5) (hy : G.degree y = 5) :
    (degreeClass G 5).card ≤ 5 := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hxyD : ({x,y}:Finset V) ⊆ D := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hx,_,exy,hy⟩
    · exact mem_filter.mpr ⟨(mem_degreeClass G _ 5).2 hy,_,exy.symm,hx⟩
  have hD2 := card_le_card hxyD
  rw [card_pair exy.ne] at hD2
  obtain ⟨hb,he⟩ := r63c_paired_charge_budget hc hS hmin hgood
  change A.card+D.card+4*(ActualClean G).card ≤ 8 at hb
  change 2 ≤ D.card at hD2
  by_contra hn
  change ¬ A.card ≤ 5 at hn
  have ha : A.card = 6 := by omega
  have hd : D.card = 2 := by omega
  have hc0 : (ActualClean G).card = 0 := by omega
  have hO := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hO
  have hO4 : O.card = 4 := by omega
  have hquarter := he (by change A.card+D.card+4*(ActualClean G).card=8; omega)
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < O.card by omega)
  have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
  obtain ⟨hY,hSat⟩ := r58c_quarter_owner_saturated hc hS hmin hv5
    (fun w e h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,w,e,h⟩))
    (hquarter v hv)
  let Y := fullNeighbours G v
  have hOsub : O ⊆ A := sdiff_subset
  have hYsub : Y ⊆ degreeClass G 7 := fun w hw =>
    (mem_degreeClass G w 7).2 ((mem_fullNeighbours G v w).1 hw).2
  apply r56c_no_K45 hc O hOsub Y hYsub hO4 hY
  intro a ha w hw
  have hsub : lowHits G w ⊆ O := by
    intro u hu
    obtain ⟨ewu,hu5⟩ := (mem_lowHits G w u).1 hu
    have hu'5 : G.degree u = 5 := by have := hmin u; omega
    refine mem_sdiff.mpr ⟨(mem_degreeClass G u 5).2 hu'5,?_⟩
    intro huD
    obtain ⟨_,z,e,hz⟩ := mem_filter.mp huD
    have hw7 := ((mem_fullNeighbours G v w).1 hw).2
    have hwU : w ∈ fullNeighbours G u := (mem_fullNeighbours G u w).2 ⟨ewu.symm,hw7⟩
    have h := r64_saturated_five_all_full hc hu'5 hwU (by rw [hSat w hw]) z e
    omega
  have hEq : lowHits G w = O := eq_of_subset_of_card_le hsub (by rw [hO4,hSat w hw])
  exact ((mem_lowHits G w a).1 (hEq.symm ▸ ha)).1.symm

end Main7A2
#print axioms Main7A2.r63c_paired_charge_budget
#print axioms Main7A2.r63c_adjacent_five_count_le_five
