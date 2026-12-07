import Main7A2.AuditR77R66DoubleThreeTail
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Four actual private five-supports exhaust the five budget.
The new R66 cancellation reduces their cubic count from three to two,
and the double-three terminal forces at least two shared marks if
there is a cubic. No shared-six exclusion is assumed. -/
theorem r77_four_receivers_cubic_bound (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hp : (ActualFiveReceivers G).card = 4) :
    (degreeClass G 3).card ≤ 2 ∧
    (0 < (degreeClass G 3).card → (MarkedSix G).card ≤ 4) := by
  classical
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let R := Q \ L
  let W := degreeClass G 6
  let Wr := RigidSix G
  let W0 := W \ Wr
  have ha := r72_four_receivers_two_fives hc hS hp
  have h4 := r72_four_receivers_no_quartics hc hS hp
  have hF (v : V) (hv : v ∈ FiveVertices G) : (fullNeighbours G v).card = 2 :=
    (r72_four_receivers_five_profile hc hS hp (mem_filter.mp hv).2).1
  have hm := r74_four_receivers_marked_ge_three hc hS hp
  have hb := r43c_ordinary_private_five_budget G hc hS
  have hz : (ActualClean G).card ≤ 1 := by omega
  have hR := r77_rest_card hc hS h4
  change R.card = (FiveVertices G).card + 2 at hR
  have hA : edgesBetween G R (FiveVertices G) = 4 := by
    rw [edgesBetween_comm G R (FiveVertices G)]
    unfold edgesBetween
    calc
      _ = ∑ _ ∈ FiveVertices G, (2:ℤ) := by
        apply sum_congr rfl
        intro v hv
        have hsub := r77_five_full_in_rest hc hS (mem_filter.mp hv).2
        have he : R.filter (G.Adj v) = fullNeighbours G v := by
          ext u
          constructor
          · intro hu
            exact (mem_fullNeighbours G v u).2 ⟨(mem_filter.mp hu).2,
              (mem_degreeClass G u 7).1 (mem_sdiff.mp (mem_filter.mp hu).1).1⟩
          · intro hu
            exact mem_filter.mpr ⟨hsub hu,(mem_fullNeighbours G v u).1 hu |>.1⟩
        rw [r35c_neighboursIn_card,he,hF v hv]
        norm_num
      _ = _ := by simp [ha]
  have hI := r77_rigid_full_lower (G := G) hc
  have hsub := card_le_card (r77_marked_subset_rigid (G := G))
  change 2*(Wr.card:ℤ) + ((MarkedSix G).card:ℤ) ≤ edgesBetween G Wr Q at hI
  change (MarkedSix G).card ≤ Wr.card at hsub
  have hd := r77_rest_degree_identity hc hS h4
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W +
    edgesBetween G R R + edgesBetween G R (FiveVertices G) = 7*(R.card:ℤ) at hd
  have hcan := r76_r66_rigid_cancellation hc hS hz
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W ≥
    6*((degreeClass G 3).card:ℤ) + edgesBetween G Wr Q + edgesBetween G W0 R at hcan
  have hrr := r77_edges_nonneg (G := G) R R
  have h0 := r77_edges_nonneg (G := G) W0 R
  refine ⟨by omega,?_⟩
  intro hg
  by_contra hn
  exact r77_double_three_six_tail hc hS h4 ha hF (by omega) hg

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r77_four_receivers_cubic_bound
