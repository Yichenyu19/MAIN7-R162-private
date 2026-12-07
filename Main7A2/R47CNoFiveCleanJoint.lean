import Main7A2.R46CNoFiveTypeClosure
import Main7A2.AuditR69EightCubicFiveProfile
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem r47c_no_five_clean_joint (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (hF : FiveVertices G = ∅) :
    3*(degreeClass G 3).card + 4*(TwoSixQuartics G).card ≤
      7*(ActualClean G).card := by
  classical
  let L := privateCubicSupports G
  let W := TwoSixQuarticLeaves G
  let Z := ActualClean G
  have hP : ActualFiveReceivers G = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨_,_,v,hv,_⟩ := mem_filter.mp hw
    have hm : v ∈ FiveVertices G := mem_filter.mpr ⟨mem_univ _,hv⟩
    rw [hF] at hm
    simp at hm
  have hL : (L.card:ℤ) ≤ edgesBetween G L Z := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun v hv => r35c_private_cubic_receiver G hc hv)
    rw [hP,union_empty] at h
    simpa [Z] using h
  have hW : 2*(W.card:ℤ) ≤ edgesBetween G W Z := by
    unfold edgesBetween
    have hh (s : V) (hs : s ∈ W) : 2 ≤ neighboursIn G Z s := by
      obtain ⟨hs6,v,hv,e⟩ := mem_filter.mp hs
      obtain ⟨hv4,hf⟩ := mem_filter.mp hv
      have h := r46c_six_four_clean_lower G hc ((mem_degreeClass G v 4).1 hv4)
        ((mem_degreeClass G s 6).1 hs6) e
      rw [hf] at h
      change 4 ≤ (2:ℤ) + neighboursIn G Z s at h
      omega
    have hh' := sum_le_sum (s := W) hh
    simpa [Z,mul_comm] using hh'
  have hdis : Disjoint L W := by
    apply disjoint_left.mpr
    intro v hv hw
    have h7 := (mem_degreeClass G v 7).1 (mem_filter.mp (mem_sdiff.mp hv).1).1
    have h6 := (mem_degreeClass G v 6).1 (mem_filter.mp hw).1
    omega
  have hcap : edgesBetween G Z (L ∪ W) ≤ 7*(Z.card:ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ w ∈ Z, (7:ℤ) := by
        apply sum_le_sum
        intro w hw
        have hw7 := (mem_filter.mp hw).2.1
        have hs : (L ∪ W).filter (G.Adj w) ⊆ G.neighborFinset w := by
          intro u hu
          exact (G.mem_neighborFinset w u).2 (mem_filter.mp hu).2
        have h := card_le_card hs
        rw [SimpleGraph.card_neighborFinset_eq_degree,hw7] at h
        rw [r35c_neighboursIn_card]
        omega
      _ = _ := by simp [mul_comm]
  rw [edgesBetween_comm G Z (L ∪ W)] at hcap
  have he : edgesBetween G (L ∪ W) Z = edgesBetween G L Z + edgesBetween G W Z := by
    unfold edgesBetween
    exact sum_union hdis
  rw [he] at hcap
  have hLcard := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty] at hLcard
  change L.card + 0 = 3*(degreeClass G 3).card at hLcard
  have hWcard := r45c_two_six_quartic_leaf_count G hc hS
  change W.card = 2*(TwoSixQuartics G).card at hWcard
  change 3*(degreeClass G 3).card + 4*(TwoSixQuartics G).card ≤ 7*Z.card
  omega

end Main7A2
#print axioms Main7A2.r47c_no_five_clean_joint
