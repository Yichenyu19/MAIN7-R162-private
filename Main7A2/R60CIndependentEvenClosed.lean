import Main7A2.R60CSixTwoClosed
import Main7A2.R53CSmallEvenClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The independent minimum-five dichotomy is now reduced to
the single 15-vertex exceptional pattern. -/
theorem r60c_independent_dichotomy_except_one (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y) :
    Fintype.card V ≤ 14 ∨ (degreeClass G 6).card = 0 ∨
      ((degreeClass G 5).card = 6 ∧ (degreeClass G 6).card = 1 ∧
        (ActualClean G).card = 0 ∧ Fintype.card V = 15) := by
  rcases r59c_independent_dichotomy_except_six hc hS hmin hind with h | h | ⟨ha,hwlo,hwhi,hz⟩
  · exact .inl h
  · exact .inr (.inl h)
  · have hw : (degreeClass G 6).card = 1 := by
      by_contra hn
      exact r60c_independent_six_two_impossible hc hS hmin hind ha (by omega) hz
    have hn := r57c_min_five_order hc hS hmin
    exact .inr (.inr ⟨ha,hw,hz,by omega⟩)

/-- Complete independent minimum-five even matching clause.
No general saturated-pair exclusion or external density input
is needed, because the only remaining numerical exception is odd. -/
theorem r60c_independent_even_perfect_matching (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (heven : Even (Fintype.card V)) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rcases r60c_independent_dichotomy_except_one hc hS hmin hind with h | h | ⟨_,_,_,hn⟩
  · exact r53c_small_even_perfect_matching hc hmin h heven
  · apply r56c_independent_five_matching hc hS hmin _ hind
    intro v hv
    have hm := (mem_degreeClass G v 6).2 hv
    rw [card_eq_zero.mp h] at hm
    simp at hm
  · rw [hn] at heven
    exact False.elim ((by decide : ¬ Even (15:ℕ)) heven)

/-- The last odd exception has a unique six-vertex, exactly two
marked five-owners and four all-full owners. -/
theorem r60c_six_one_owner_profile (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hmin : ∀ v, 5 ≤ G.degree v)
    (hind : ∀ x y, G.degree x = 5 → G.degree y = 5 → ¬ G.Adj x y)
    (ha : (degreeClass G 5).card = 6) (hw : (degreeClass G 6).card = 1)
    (hz : (ActualClean G).card = 0) :
    ∃ q ∈ degreeClass G 7, (lowHits G q).card = 4 ∧
      (∀ v ∈ lowHits G q, ∀ u, G.Adj v u → G.degree u = 7) ∧
      ∃ s, degreeClass G 6 = {s} ∧
        (degreeClass G 5 \ lowHits G q).card = 2 ∧
        (∀ v ∈ degreeClass G 5 \ lowHits G q, G.Adj v s) ∧
        edgesBetween G (degreeClass G 5) (degreeClass G 7) = 28 := by
  classical
  let A := degreeClass G 5
  let W := degreeClass G 6
  let Q := degreeClass G 7
  obtain ⟨s,hs⟩ := card_eq_one.mp hw
  have hsW : s ∈ W := by change s ∈ degreeClass G 6; rw [hs]; simp
  have hs6 := (mem_degreeClass G s 6).1 hsW
  have hI0 : edgesBetween G W A + edgesBetween G W Q = 6 := by
    have hp := r57c_min_five_partition hc hmin s
    change neighboursIn G A s + neighboursIn G W s + neighboursIn G Q s = _ at hp
    have h0 : neighboursIn G W s = 0 := by
      rw [r35c_neighboursIn_card]
      change (((degreeClass G 6).filter (G.Adj s)).card:ℤ) = 0
      rw [hs]
      simp
    rw [h0,add_zero,hs6] at hp
    unfold edgesBetween
    change (∑ v ∈ degreeClass G 6, neighboursIn G A v) +
      (∑ v ∈ degreeClass G 6, neighboursIn G Q v) = 6
    rw [hs,sum_singleton,sum_singleton]
    exact hp
  rw [edgesBetween_comm G W A] at hI0
  obtain ⟨hJ,hI,_,hR⟩ := r59c_independent_incidence_bounds hc hS hmin hind
  let R := W.filter (fun v => ∃ a ∈ A, G.Adj v a)
  change edgesBetween G A W ≤ 2*(R.card:ℤ) at hJ
  change edgesBetween G W Q ≤ edgesBetween G A W + 8-(A.card:ℤ)+_ at hI
  change (R.card:ℤ) ≤ W.card at hR
  change A.card = 6 at ha
  change W.card = 1 at hw
  have hJ' : edgesBetween G A W = 2*(W.card:ℤ) := by omega
  obtain ⟨q,hq,hq4⟩ := r59c_six_owners_saturation hc hS hmin hind ha (by change W.card ≤ 2; omega)
  obtain ⟨hO,hfull,hall⟩ := r60c_saturated_owner_split hc hmin ha hq hq4 hJ'
  have hF := r60c_independent_full_incidence hc hmin hind
  change edgesBetween G A Q + edgesBetween G A W = 5*(A.card:ℤ) at hF
  exact ⟨q,hq,hq4,hfull,s,hs,hO,fun v hv => hall v hv s hsW,by
    change edgesBetween G A Q = 28
    omega⟩

end Main7A2
#print axioms Main7A2.r60c_independent_dichotomy_except_one
#print axioms Main7A2.r60c_independent_even_perfect_matching
#print axioms Main7A2.r60c_six_one_owner_profile
