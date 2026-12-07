import Main7A2.R63CMinFiveLoad
import Main7A2.AuditR86NearSixPivotProjection
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r64c_paired_five_incidence (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G) :
    edgesBetween G (degreeClass G 5) (degreeClass G 5) = ((PairedFive G).card:ℤ) ∧
    Even (PairedFive G).card := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  have hpoint (v : V) (hv : v ∈ A) :
      neighboursIn G A v = if v ∈ D then 1 else 0 := by
    rw [r35c_neighboursIn_card]
    by_cases hd : v ∈ D
    · obtain ⟨_,w,e,hw⟩ := mem_filter.mp hd
      have hW : A.filter (G.Adj v) = {w} := by
        ext u
        rw [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hu,eu⟩
          exact r63c_five_induced_matching hc hS hmin hgood
            ((mem_degreeClass G u 5).1 hu) ((mem_degreeClass G v 5).1 hv) hw eu e
        · rintro rfl
          exact ⟨(mem_degreeClass G u 5).2 hw,e⟩
      simp [hW,hd]
    · have hW : A.filter (G.Adj v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨hwA,e⟩ := mem_filter.mp hw
        exact hd (mem_filter.mpr ⟨hv,w,e,(mem_degreeClass G w 5).1 hwA⟩)
      simp [hW,hd]
  have hDA : D ⊆ A := filter_subset _ _
  have hE : A.filter (fun v => v ∈ D) = D := by
    ext v
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨hDA h,h⟩⟩
  have hsum : edgesBetween G A A = (D.card:ℤ) := by
    unfold edgesBetween
    rw [sum_congr rfl hpoint,← sum_filter,hE,sum_const,nsmul_eq_mul,mul_one]
  refine ⟨hsum,?_⟩
  have hev := Main7A2.sum_neighboursIn_eq_two_induced_edges G A
  change edgesBetween G A A = _ at hev
  rw [hsum] at hev
  refine ⟨(G.induce (↑A : Set V)).edgeFinset.card,?_⟩
  change D.card = _
  omega

theorem r64c_five_six_point_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G)
    {v : V} (hv : v ∈ degreeClass G 5) :
    neighboursIn G (degreeClass G 6) v ≤ if v ∈ PairedFive G then 1 else 3 := by
  classical
  have hv5 := (mem_degreeClass G v 5).1 hv
  have hp := r57c_min_five_partition hc hmin v
  rw [hv5] at hp
  have hnon : 0 ≤ neighboursIn G (degreeClass G 5) v := by
    rw [r35c_neighboursIn_card]
    positivity
  by_cases hd : v ∈ PairedFive G
  · obtain ⟨_,u,e,hu⟩ := mem_filter.mp hd
    have hF := full_count_val G hc e
    rw [hu] at hF
    have hA : 1 ≤ neighboursIn G (degreeClass G 5) v := by
      rw [r35c_neighboursIn_card]
      have hm : u ∈ (degreeClass G 5).filter (G.Adj v) :=
        mem_filter.mpr ⟨(mem_degreeClass G u 5).2 hu,e⟩
      have h := card_pos.mpr (show ((degreeClass G 5).filter (G.Adj v)).Nonempty from ⟨u,hm⟩)
      omega
    rw [if_pos hd]
    omega
  · have hf := five_full_count_ge_two_R41 hc hv5
    rw [r60c_fullNeighbours_eq_filter] at hf
    have hF : 2 ≤ neighboursIn G (degreeClass G 7) v := by
      rw [r35c_neighboursIn_card]
      omega
    rw [if_neg hd]
    omega

theorem r64c_five_six_total_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hmin : ∀ v, 5 ≤ G.degree v) (hgood : NearGoodFiveFive G) :
    edgesBetween G (degreeClass G 5) (degreeClass G 6) ≤
      3*((degreeClass G 5).card:ℤ)-2*((PairedFive G).card:ℤ) := by
  classical
  let A := degreeClass G 5
  let D := PairedFive G
  let O := A \ D
  have hDA : D ⊆ A := filter_subset _ _
  have hcard := card_sdiff_add_card_eq_card hDA
  change O.card+D.card=A.card at hcard
  have hsD := sum_le_sum (s := D) (fun v hv => by
    have h := r64c_five_six_point_bound hc hS hmin hgood (hDA hv)
    simpa [D,hv] using h)
  have hsO := sum_le_sum (s := O) (fun v hv => by
    have h := r64c_five_six_point_bound hc hS hmin hgood (mem_sdiff.mp hv).1
    simpa [D,(mem_sdiff.mp hv).2] using h)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hsD hsO
  have he := sum_sdiff (f := fun v => neighboursIn G (degreeClass G 6) v) hDA
  change (∑ v ∈ O, neighboursIn G (degreeClass G 6) v) +
    (∑ v ∈ D, neighboursIn G (degreeClass G 6) v) =
    edgesBetween G A (degreeClass G 6) at he
  change edgesBetween G A (degreeClass G 6) ≤ 3*(A.card:ℤ)-2*(D.card:ℤ)
  omega

end Main7A2
#print axioms Main7A2.r64c_paired_five_incidence
#print axioms Main7A2.r64c_five_six_point_bound
#print axioms Main7A2.r64c_five_six_total_bound
