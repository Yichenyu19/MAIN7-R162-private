import Main7A2.R50CNoFiveClosed
import Main7A2.AuditR74FourCubicClosed
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2600000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r51c_five_exists (hc : SevenCritical G) (hS : defectSum G ≤ 2) :
    (FiveVertices G).Nonempty := by
  by_contra hn
  exact r50c_no_five_closed G hc hS (not_nonempty_iff_eq_empty.mp hn)

/-- Widecore's first reduction, without external Lemma 2.11. -/
theorem r51c_no_four_six (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p s : V} (hp : G.degree p = 4) (hs : G.degree s = 6)
    (e : G.Adj p s) : False := by
  classical
  obtain ⟨y,hyF⟩ := r51c_five_exists G hc hS
  have hy := (mem_filter.mp hyF).2
  have hz := r43c_ordinary_five_clean_le_one G hc hS hy
  have hcap := r47c_six_private_clean_lower G hc hp hs e
  have hZ := card_filter_le (s := ActualClean G) (G.Adj s)
  have hP := card_filter_le (s := fullNeighbours G p) (fun w => (lowHits G w).card = 1)
  change (PrivateFourSlots G p).card ≤ (fullNeighbours G p).card at hP
  have hnF : s ∉ fullNeighbours G p := by
    intro h
    have hh := ((mem_fullNeighbours G p s).1 h).2
    omega
  have hsub : insert s (fullNeighbours G p) ⊆ G.neighborFinset p := by
    intro w hw
    rcases mem_insert.mp hw with h | h
    · rw [h]; exact (G.mem_neighborFinset p s).2 e
    · exact (G.mem_neighborFinset p w).2 ((mem_fullNeighbours G p w).1 h).1
  have hf := card_le_card hsub
  rw [card_insert_of_notMem hnF,SimpleGraph.card_neighborFinset_eq_degree,hp] at hf
  have hf3 : (fullNeighbours G p).card = 3 := by omega
  have hp3 : (PrivateFourSlots G p).card = 3 := by omega
  have hz1 : (ActualClean G).card = 1 := by omega
  have hμ := four_weighted_capacity_identity hc hp
    (fun v ev hv => r44c_no_tight45 G hc hS hp hv ev)
  rw [hf3,hp3] at hμ
  have hh : (0:ℚ) ≤ (HalfFourSlots G p).card := by positivity
  have hpμ : 1 ≤ clmzCharge G p := by linarith
  have hb := r43c_ordinary_joint_budget G hc hS
  rw [hz1] at hb
  have hnon := (r43c_ordinary_gateway G hc hS).2.2.2.2
  have h4 := single_le_sum (f := clmzCharge G) (fun v _ => hnon v)
    ((mem_degreeClass G p 4).2 hp)
  have h5 := single_le_sum (f := clmzCharge G) (fun v _ => hnon v) hyF
  have hpos := five_charge_strict_positive hc hy
  norm_num at hb
  linarith

theorem r51c_quartic_all_full (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p : V} (hp : G.degree p = 4) :
    ∀ v, G.Adj p v → G.degree v = 7 := by
  intro v e
  have hsum := critical_adj_degree_sum G hc e
  have hmax := hc.max_degree_le v
  have hn5 : G.degree v ≠ 5 := fun h => r44c_no_tight45 G hc hS hp h e
  have hn6 : G.degree v ≠ 6 := fun h => r51c_no_four_six G hc hS hp h e
  omega

theorem r51c_quartic_full_card (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {p : V} (hp : G.degree p = 4) :
    (fullNeighbours G p).card = 4 := by
  classical
  have he : fullNeighbours G p = G.neighborFinset p := by
    ext w
    rw [mem_fullNeighbours,G.mem_neighborFinset]
    exact ⟨And.left,fun h => ⟨h,r51c_quartic_all_full G hc hS hp w h⟩⟩
  rw [he,SimpleGraph.card_neighborFinset_eq_degree,hp]

end Main7A2
#print axioms Main7A2.r51c_five_exists
#print axioms Main7A2.r51c_no_four_six
#print axioms Main7A2.r51c_quartic_all_full
#print axioms Main7A2.r51c_quartic_full_card
#print axioms Main7A2.AuditSpecial.r74_ordinary_cubic_le_three
