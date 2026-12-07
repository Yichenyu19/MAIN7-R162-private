import Main7A2.R60CIndependentEvenClosed
import Main7A2.AuditR83R66MinFiveTerminals
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exact deficit equality: a four-element set of nonsaturated
supports consumes the entire four-slot deficit. -/
theorem r61c_four_deficit_rigidity (Q F : Finset V) (d : V → ℕ)
    (hF : F ⊆ Q) (h4 : F.card = 4) (hQ : Q.card = 8)
    (hcap : ∀ v ∈ Q, d v ≤ 4)
    (hsmall : ∀ v ∈ F, d v ≤ 3)
    (hsum : ∑ v ∈ Q, d v = 28) :
    (∀ v ∈ F, d v = 3) ∧ (∀ v ∈ Q \ F, d v = 4) := by
  classical
  let B := Q \ F
  have hB := card_sdiff_add_card_eq_card hF
  change B.card + F.card = Q.card at hB
  have hB4 : B.card = 4 := by omega
  have hsplit := sum_sdiff (f := d) hF
  change (∑ v ∈ B, d v) + (∑ v ∈ F, d v) = _ at hsplit
  have h1 := sum_le_sum (s := F) hsmall
  have h2 := sum_le_sum (s := B) (fun v hv => hcap v (mem_sdiff.mp hv).1)
  simp only [sum_const,nsmul_eq_mul,h4,hB4] at h1 h2
  constructor
  · intro v hv
    have h := sum_le_sum (s := F.erase v) (fun w hw => hsmall w (mem_erase.mp hw).2)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,h4] at h
    have he := sum_erase_add (f := d) (a := v) F hv
    have hle := hsmall v hv
    omega
  · intro v hv
    change v ∈ B at hv
    have h := sum_le_sum (s := B.erase v) (fun w hw => hcap w (mem_sdiff.mp (mem_erase.mp hw).2).1)
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hv,hB4] at h
    have he := sum_erase_add (f := d) (a := v) B hv
    have hle := hcap v (mem_sdiff.mp hv).1
    omega

/-- The marked owner's four full neighbours are exactly the
four nonsaturated supports in the odd exceptional pattern. -/
theorem r61c_six_one_exact_supports (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (ha : (degreeClass G 5).card = 6) (hw : (degreeClass G 6).card = 1)
    (hz : (ActualClean G).card = 0) :
    ∃ (q s : V) (T B : Finset V),
      q ∈ B ∧ B ⊆ degreeClass G 7 ∧ T = lowHits G q ∧ T.card = 4 ∧ B.card = 4 ∧
      (∀ v ∈ B, lowHits G v = T) ∧
      (∀ v ∈ T, ∀ u ∈ B, G.Adj v u) ∧
      (∀ v ∈ T, ∀ u, G.Adj v u → G.degree u = 7) ∧
      degreeClass G 6 = {s} ∧
      (∀ v ∈ degreeClass G 5 \ T, fullNeighbours G v = degreeClass G 7 \ B) := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  obtain ⟨q,hq,hq4,hfull,s,hs,hO2,hall,hI⟩ :=
    r60c_six_one_owner_profile hc hS hmin hind ha hw hz
  let T := lowHits G q
  let O := A \ T
  change O.card = 2 at hO2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < O.card by omega)
  have hx5 := (mem_degreeClass G x 5).1 (mem_sdiff.mp hx).1
  have hs6 : G.degree s = 6 := by
    apply (mem_degreeClass G s 6).1
    rw [hs]
    simp
  have marked (v : V) (hv : v ∈ O) :
      (fullNeighbours G v).card = 4 ∧
        ∀ u ∈ fullNeighbours G v, (lowHits G u).card ≤ 3 := by
    have hv5 := (mem_degreeClass G v 5).1 (mem_sdiff.mp hv).1
    have ev := hall v hv
    have hp := r68_five_six_full_partition hc hv5
      (fun w _ h => by have := hmin w; omega)
      (fun w e h => hind v w hv5 h e)
    have he : (G.neighborFinset v).filter (fun w => G.degree w = 6) = {s} := by
      ext w
      constructor
      · intro h
        have hm := (mem_degreeClass G w 6).2 (mem_filter.mp h).2
        rwa [hs] at hm
      · intro h
        rw [mem_singleton] at h
        subst w
        exact mem_filter.mpr ⟨(G.mem_neighborFinset v s).2 ev,hs6⟩
    rw [he,card_singleton] at hp
    refine ⟨by omega,?_⟩
    intro u hu
    by_contra hn
    have h := r64_saturated_five_all_full hc hv5 hu (by omega) s ev
    omega
  let F := fullNeighbours G x
  let B := Q \ F
  have hF4 : F.card = 4 := (marked x hx).1
  have hFQ : F ⊆ Q := fun v hv => (mem_degreeClass G v 7).2 ((mem_fullNeighbours G x v).1 hv).2
  have hQ8 := (r51c_min_five_profile G hc hS hmin).1
  have hFive : FiveVertices G = A := by ext v; simp [FiveVertices,A]
  rw [hFive] at hQ8
  have hQ : Q.card = 8 := by change Q.card = A.card+2 at hQ8; change A.card=6 at ha; omega
  have hcap (v : V) (hv : v ∈ Q) : (lowHits G v).card ≤ 4 := by
    by_cases he : (lowHits G v).Nonempty
    · obtain ⟨u,hu⟩ := he
      obtain ⟨e,hd⟩ := (mem_lowHits G v u).1 hu
      have hh := full_lowHits_bound G hc ((mem_degreeClass G v 7).1 hv) e
      have hm := hmin u
      omega
    · rw [not_nonempty_iff_eq_empty.mp he,card_empty]
      decide
  have hsum : ∑ v ∈ Q, (lowHits G v).card = 28 := by
    have h : (∑ v ∈ Q, ((lowHits G v).card:ℤ)) = 28 := by
      rw [edgesBetween_comm G (degreeClass G 5)] at hI
      change edgesBetween G Q A = 28 at hI
      unfold edgesBetween at hI
      dsimp [A] at hI
      simpa only [r35c_neighboursIn_card,← r60c_lowHits_eq_five_filter hmin] using hI
    exact_mod_cast h
  obtain ⟨h3,h4⟩ := r61c_four_deficit_rigidity Q F (fun v => (lowHits G v).card)
    hFQ hF4 hQ hcap (marked x hx).2 hsum
  have hB4 : B.card = 4 := by
    dsimp [B]
    rw [card_sdiff_of_subset hFQ,hQ,hF4]
  have hqB : q ∈ B := by
    refine mem_sdiff.mpr ⟨hq,?_⟩
    intro h
    have := h3 q h
    omega
  have hT : ∀ v ∈ B, lowHits G v = T := by
    intro v hv
    have hsub : lowHits G v ⊆ T := by
      intro u hu
      by_contra hn
      obtain ⟨e,hd⟩ := (mem_lowHits G v u).1 hu
      have hu5 : G.degree u = 5 := by have := hmin u; omega
      have huO : u ∈ O := mem_sdiff.mpr ⟨(mem_degreeClass G u 5).2 hu5,hn⟩
      have hvF := (mem_fullNeighbours G u v).2 ⟨e.symm,(mem_degreeClass G v 7).1 (mem_sdiff.mp hv).1⟩
      have h := (marked u huO).2 v hvF
      have h' := h4 v hv
      omega
    apply eq_of_subset_of_card_le hsub
    change T.card ≤ (lowHits G v).card
    rw [h4 v hv]
    exact hq4.le
  have hMarked (v : V) (hv : v ∈ O) : fullNeighbours G v = Q \ B := by
    have hsub : fullNeighbours G v ⊆ F := by
      intro u hu
      have huQ := (mem_degreeClass G u 7).2 ((mem_fullNeighbours G v u).1 hu).2
      by_contra hn
      have huB : u ∈ B := mem_sdiff.mpr ⟨huQ,hn⟩
      have h := (marked v hv).2 u hu
      have h' := h4 u huB
      omega
    have he := eq_of_subset_of_card_le hsub (by rw [hF4,(marked v hv).1])
    rw [he]
    ext u
    simp only [B,mem_sdiff]
    constructor
    · intro hu
      exact ⟨hFQ hu,fun h => h.2 hu⟩
    · intro hu
      by_contra hn
      exact hu.2 ⟨hu.1,hn⟩
  exact ⟨q,s,T,B,hqB,sdiff_subset,rfl,hq4,hB4,hT,
    fun v hv u hu => ((mem_lowHits G u v).1 (by rw [hT u hu]; exact hv)).1.symm,
    hfull,hs,hMarked⟩

end Main7A2
#print axioms Main7A2.r61c_four_deficit_rigidity
#print axioms Main7A2.r61c_six_one_exact_supports
