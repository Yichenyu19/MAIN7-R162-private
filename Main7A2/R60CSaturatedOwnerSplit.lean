import Main7A2.R59CSixOwnerSaturation
open Main7 Finset Main7A2.AuditParity Main7.ProperEdgeColouring
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r60c_lowHits_eq_five_filter (hmin : ∀ v, 5 ≤ G.degree v) (q : V) :
    lowHits G q = (degreeClass G 5).filter (G.Adj q) := by
  classical
  ext v
  rw [mem_lowHits,mem_filter,mem_degreeClass]
  have h := hmin v
  constructor
  · rintro ⟨e,hd⟩
    exact ⟨by omega,e⟩
  · rintro ⟨hd,e⟩
    exact ⟨e,by omega⟩

theorem r60c_fullNeighbours_eq_filter (v : V) :
    fullNeighbours G v = (degreeClass G 7).filter (G.Adj v) := by
  classical
  ext w
  rw [mem_fullNeighbours,mem_filter,mem_degreeClass]
  tauto

/-- The four physical owners at a saturated support have no six-leg.
If the five-to-six incidence exhausts the two remaining owners'
capacity, every remaining owner is adjacent to every six. -/
theorem r60c_saturated_owner_split (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    (ha : (degreeClass G 5).card = 6)
    {q : V} (hq : q ∈ degreeClass G 7) (hsat : (lowHits G q).card = 4)
    (hJ : edgesBetween G (degreeClass G 5) (degreeClass G 6) =
      2*((degreeClass G 6).card:ℤ)) :
    let T := lowHits G q
    let O := degreeClass G 5 \ T
    O.card = 2 ∧ (∀ v ∈ T, ∀ u, G.Adj v u → G.degree u = 7) ∧
      ∀ v ∈ O, ∀ s ∈ degreeClass G 6, G.Adj v s := by
  classical
  dsimp only
  let A := degreeClass G 5
  let W := degreeClass G 6
  let T := lowHits G q
  let O := A \ T
  have hTA : T ⊆ A := by
    rw [show T = A.filter (G.Adj q) from r60c_lowHits_eq_five_filter hmin q]
    exact filter_subset _ _
  have hO := card_sdiff_add_card_eq_card hTA
  change O.card + T.card = A.card at hO
  change A.card = 6 at ha
  change T.card = 4 at hsat
  have hO2 : O.card = 2 := by omega
  have hfull (v : V) (hv : v ∈ T) (u : V) (e : G.Adj v u) : G.degree u = 7 := by
    have hv5 := (mem_degreeClass G v 5).1 (hTA hv)
    have eq := (mem_lowHits G q v).1 hv
    exact r64_saturated_five_all_full hc hv5 ((mem_fullNeighbours G v q).2
      ⟨eq.1.symm,(mem_degreeClass G q 7).1 hq⟩) (by change 4 ≤ T.card; omega) u e
  have hzero : ∑ v ∈ T, neighboursIn G W v = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [r35c_neighboursIn_card]
    have he : W.filter (G.Adj v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have h6 := (mem_degreeClass G u 6).1 (mem_filter.mp hu).1
      have h7 := hfull v hv u (mem_filter.mp hu).2
      omega
    simp [he]
  have hs := sum_sdiff (f := fun v => neighboursIn G W v) hTA
  change (∑ v ∈ O, neighboursIn G W v) + (∑ v ∈ T, neighboursIn G W v) =
    edgesBetween G A W at hs
  change edgesBetween G A W = 2*(W.card:ℤ) at hJ
  rw [hzero,add_zero,hJ] at hs
  have hle (v : V) : neighboursIn G W v ≤ (W.card:ℤ) := by
    rw [r35c_neighboursIn_card]
    exact_mod_cast card_filter_le W (G.Adj v)
  refine ⟨hO2,hfull,?_⟩
  intro v hv s hsW
  change v ∈ O at hv
  change s ∈ W at hsW
  have hh := sum_le_sum (s := O.erase v) (fun u _ => hle u)
  simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hO2] at hh
  norm_num at hh
  have hsplit := sum_erase_add (f := fun u => neighboursIn G W u) (a := v) O hv
  have hvle := hle v
  have hvW : neighboursIn G W v = (W.card:ℤ) := by omega
  rw [r35c_neighboursIn_card] at hvW
  have hE : W.filter (G.Adj v) = W :=
    eq_of_subset_of_card_le (filter_subset _ _) (by exact_mod_cast hvW.ge)
  exact (mem_filter.mp (hE.symm ▸ hsW)).2

/-- A five-owner sharing both six roots with another independent
five-owner cannot share a full support with that owner. -/
theorem r60c_two_six_disjoint_full (hc : SevenCritical G)
    {x y s t : V} (hx : G.degree x = 5) (hy : G.degree y = 5)
    (hxy : x ≠ y) (hind : ¬ G.Adj x y)
    (hs : G.degree s = 6) (ht : G.degree t = 6) (hts : t ≠ s)
    (ex : G.Adj x s) (ey : G.Adj y s) (ext : G.Adj x t) :
    Disjoint (fullNeighbours G x) (fullNeighbours G y) := by
  classical
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨ev,hv7⟩ := (mem_fullNeighbours G x v).1 hv
  have hvs : v ≠ s := by intro h; rw [h,hs] at hv7; omega
  have htv : t ≠ v := by intro h; rw [h] at ht; omega
  exact r80_shared_six_two_rows_impossible hc ex.symm ey.symm hs hx hy hxy hind
    ht hts ext ext hts ev hvs htv (.inr (by omega)) (.inl ((mem_fullNeighbours G y v).1 hw).1)

/-- Two six-neighbours exhaust the six part of the star and force
two small actual full supports. -/
theorem r60c_two_six_small_supports (hc : SevenCritical G)
    (hmin : ∀ v, 5 ≤ G.degree v)
    {x s t : V} (hx : G.degree x = 5)
    (hn5 : ∀ v, G.Adj x v → G.degree v ≠ 5)
    (hs : G.degree s = 6) (ht : G.degree t = 6) (hts : t ≠ s)
    (ex : G.Adj x s) (et : G.Adj x t)
    (hw : (degreeClass G 6).card = 2) :
    2 ≤ (SmallFiveSupports G x).card := by
  classical
  have hp := r68_five_six_full_partition hc hx
    (fun v _ h => by have := hmin v; omega) hn5
  have hsub : (G.neighborFinset x).filter (fun v => G.degree v = 6) ⊆ degreeClass G 6 :=
    fun v hv => (mem_degreeClass G v 6).2 (mem_filter.mp hv).2
  have hcard := card_le_card hsub
  have l := (fanRoot_adj_of_ne et.symm hts et.ne.symm).symm
  exact five_two_six_two_small hc
    (show TwoSixPaymentRoot G s x t from ⟨ex.symm,hs,hx,ht,hts,l,by omega⟩)

end Main7A2
#print axioms Main7A2.r60c_lowHits_eq_five_filter
#print axioms Main7A2.r60c_fullNeighbours_eq_filter
#print axioms Main7A2.r60c_saturated_owner_split
#print axioms Main7A2.r60c_two_six_disjoint_full
#print axioms Main7A2.r60c_two_six_small_supports
