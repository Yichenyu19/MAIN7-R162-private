import Main7A2.AuditR72FourCubicSignature
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r72_four_receivers_five_profile (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4)
    {y : V} (hy : G.degree y = 5) :
    (fullNeighbours G y).card = 2 ∧ PNeighbours G y = fullNeighbours G y := by
  classical
  have hb := r68_joint_receiver_slack_budget hc hS
  have hE : OrdinaryFiveExtra G = ∅ := card_eq_zero.mp (by omega)
  have hf : (fullNeighbours G y).card = 2 := by
    by_contra hn
    have hm : y ∈ OrdinaryFiveExtra G :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hy⟩,hn⟩
    rw [hE] at hm
    simp at hm
  have h4 : ∀ v, G.Adj y v → G.degree v ≠ 4 := by
    intro v e hv
    exact r44c_no_tight45 G hc hS hv hy e.symm
  refine ⟨hf,Subset.antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨hp,e⟩ := mem_filter.mp hw
    exact (mem_fullNeighbours G y w).2 ⟨e,(mem_filter.mp hp).2.1⟩
  · intro w hw
    have hL := five_two_full_all_private hc hy hf h4 w hw
    have hP := (five_receiver_iff_one_on_edge hc hy hw).2 (by simp [hL])
    exact mem_filter.mpr ⟨hP,((mem_fullNeighbours G y w).1 hw).1⟩

theorem r72_four_receivers_two_fives (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4) :
    (FiveVertices G).card = 2 := by
  classical
  have hs := five_owner_incidence_sum (G := G) (ActualFiveReceivers G)
    (fun w hw => private_five_unique_owner hw)
  change (∑ y ∈ FiveVertices G, ((PNeighbours G y).card:ℚ)) = _ at hs
  have h (y : V) (hy : y ∈ FiveVertices G) : ((PNeighbours G y).card:ℚ) = 2 := by
    obtain ⟨h1,h2⟩ := r72_four_receivers_five_profile hc hS hp (mem_filter.mp hy).2
    rw [h2,h1]
    norm_num
  rw [sum_congr rfl h,hp] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have hq : ((FiveVertices G).card:ℚ) = 2 := by norm_num at hs; linarith
  exact_mod_cast hq

theorem r72_four_receivers_no_quartics (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hp : (ActualFiveReceivers G).card = 4)
    (v : V) : G.degree v ≠ 4 := by
  classical
  intro hv
  have hz := r43c_ordinary_private_five_budget G hc hS
  have hf := r71_no_clean_quartic_all_full hc hS (by omega) hv
  let F := fullNeighbours G v
  let B := F.filter (fun w => ∃ u, u ≠ v ∧ G.Adj w u ∧ G.degree u ≤ 4)
  have hB : B.card ≤ 2 := r46c_four_strong_bad_count hc hv hf
  have hsub : F ⊆ B := by
    intro w hw
    obtain ⟨evw,hw7⟩ := (mem_fullNeighbours G v w).1 hw
    have hL : lowHits G w ≠ {v} := r70_four_receivers_no_private_four hc hS hp hw7 hv
    obtain ⟨u,huv,ewu,hu⟩ := quartic_nonprivate_has_remote hv evw hL
    have hu5 : G.degree u ≠ 5 := by
      intro hu5
      have hwF : w ∈ fullNeighbours G u := (mem_fullNeighbours G u w).2 ⟨ewu.symm,hw7⟩
      obtain ⟨hf',he⟩ := r72_four_receivers_five_profile hc hS hp hu5
      have hwP : w ∈ PNeighbours G u := by rw [he]; exact hwF
      obtain ⟨_,_,z,hz5,hzL⟩ := mem_filter.mp (mem_filter.mp hwP).1
      have hvm := (mem_lowHits G w v).2 ⟨evw.symm,by omega⟩
      rw [hzL,mem_singleton] at hvm
      rw [← hvm,hv] at hz5
      omega
    exact mem_filter.mpr ⟨hw,u,huv,ewu,by omega⟩
  have hle := card_le_card hsub
  change F.card = 4 at hf
  omega

private theorem r72_eq_of_budget {S : Finset V} {f : V → ℤ} {c : ℤ}
    (hle : ∀ w ∈ S, f w ≤ c) (hsum : c*(S.card:ℤ) ≤ ∑ w ∈ S, f w)
    {w : V} (hw : w ∈ S) : f w = c := by
  have h := single_le_sum (s := S) (f := fun w => c-f w)
    (fun w hw => sub_nonneg.mpr (hle w hw)) hw
  rw [sum_sub_distrib] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have h' := hle w hw
  rw [mul_comm (S.card:ℤ) c] at h
  omega

/-- Both surviving four-cubic signatures saturate all physical
nonowner slots of every private five receiver. -/
theorem r72_four_cubic_five_receiver_saturation (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hg : (degreeClass G 3).card = 4)
    {w : V} (hw : w ∈ ActualFiveReceivers G) :
    neighboursIn G (privateCubicSupports G) w = 6 := by
  classical
  let L := privateCubicSupports G
  let P := ActualFiveReceivers G
  obtain ⟨hz,hp⟩ := r72_four_cubic_receiver_signature hc hS hg
  have hz0 : ActualClean G = ∅ := card_eq_zero.mp hz
  have hL7 (y : V) (hy : y ∈ L) : G.degree y = 7 :=
    (mem_degreeClass G y 7).1 (mem_filter.mp (mem_sdiff.mp hy).1).1
  have hLrecv (y : V) (hy : y ∈ L) : ((P.card:ℤ)/2) ≤ neighboursIn G P y := by
    rcases hp with hp | hp
    · have h := r35c_private_cubic_receiver G hc hy
      rw [hz0,empty_union] at h
      change P.card = 2 at hp
      rw [hp]
      norm_num
      exact h
    · have hh := (mem_filter.mp (mem_sdiff.mp hy).1).2
      rw [r35c_neighboursIn_card] at hh
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((degreeClass G 3).filter (G.Adj y)).card by omega)
      obtain ⟨hx3,eyx⟩ := mem_filter.mp hx
      have h := AuditReceiver.General.r38c_two_receivers_of_no_private_four hc eyx.symm
        ((mem_degreeClass G x 3).1 hx3) (hL7 y hy)
        (fun v h => by have hh := r68_ordinary_min_degree hc hS v; omega)
        (fun w z hw hz => r70_four_receivers_no_private_four hc hS hp hw hz)
      rw [hz0,empty_union] at h
      change P.card = 4 at hp
      rw [hp]
      norm_num
      exact h
  have hleft : ((P.card:ℤ)/2)*(L.card:ℤ) ≤ edgesBetween G L P := by
    unfold edgesBetween
    have h := sum_le_sum (s := L) (fun y hy => hLrecv y hy)
    simpa [mul_comm] using h
  have hcard := r35c_private_cubic_slots G hc hS (no_B_at_low_excess hc hS)
  rw [r67_C_empty_low_excess hc hS,card_empty,hg] at hcard
  change L.card + 0 = 3*4 at hcard
  have hsum : 6*(P.card:ℤ) ≤ ∑ y ∈ P, neighboursIn G L y := by
    change 6*(P.card:ℤ) ≤ edgesBetween G P L
    rw [← edgesBetween_comm G L P]
    rcases hp with hp | hp
    · change P.card = 2 at hp
      rw [hp] at hleft ⊢
      norm_num at hleft ⊢
      omega
    · change P.card = 4 at hp
      rw [hp] at hleft ⊢
      norm_num at hleft ⊢
      omega
  exact r72_eq_of_budget (fun _ h => private_five_full_slots hL7 h) hsum hw

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r72_four_receivers_five_profile
#print axioms Main7A2.AuditSpecial.r72_four_receivers_two_fives
#print axioms Main7A2.AuditSpecial.r72_four_receivers_no_quartics
#print axioms Main7A2.AuditSpecial.r72_four_cubic_five_receiver_saturation
