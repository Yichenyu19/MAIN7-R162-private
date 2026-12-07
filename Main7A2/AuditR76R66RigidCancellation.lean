import Main7A2.AuditR76R66ReceiverBudget
open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r76_receiver_full_rest (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) :
    R66Receivers G ⊆ degreeClass G 7 \ privateCubicSupports G := by
  classical
  intro w hw
  have hw7 : G.degree w = 7 := by
    rcases mem_union.mp hw with h | h
    · rcases mem_union.mp h with hZ | hP
      · exact (mem_filter.mp hZ).2.1
      · exact (mem_filter.mp hP).2.1
    · exact (mem_filter.mp h).2.1
  refine mem_sdiff.mpr ⟨(mem_degreeClass G w 7).2 hw7,?_⟩
  intro hL
  obtain ⟨_,x,hx,e⟩ := r76_private_cubic_owner hL
  have hL' := r68_cubic_neighbour_private hc hS hx e
  rcases mem_union.mp hw with h | h
  · rcases mem_union.mp h with hZ | hP
    · obtain ⟨_,_,h0⟩ := mem_filter.mp hZ
      rw [hL',card_singleton] at h0
      omega
    · obtain ⟨_,_,v,hv,hvL⟩ := mem_filter.mp hP
      have hm : v ∈ lowHits G w := by rw [hvL]; simp
      rw [hL',mem_singleton] at hm
      rw [hm] at hv
      omega
  · obtain ⟨_,_,v,hv,hvL⟩ := mem_filter.mp h
    have hm : v ∈ lowHits G w := by rw [hvL]; simp
    rw [hL',mem_singleton] at hm
    rw [hm] at hv
    omega

theorem r76_edgesBetween_mono_right {A B : Finset V} (hAB : A ⊆ B)
    (L : Finset V) : edgesBetween G L A ≤ edgesBetween G L B := by
  classical
  unfold edgesBetween
  apply sum_le_sum
  intro v hv
  rw [r35c_neighboursIn_card,r35c_neighboursIn_card]
  exact_mod_cast card_le_card (filter_subset_filter _ hAB)

theorem r76_edgesBetween_sdiff_add {A B : Finset V} (hAB : A ⊆ B)
    (C : Finset V) :
    edgesBetween G (B \ A) C + edgesBetween G A C = edgesBetween G B C := by
  unfold edgesBetween
  exact sum_sdiff hAB

/-- R66 Appendix O equation (*), now a direct statement about
the actual full and six-degree vertex sets. No no-quartic profile is
required for this inequality, only the already established low-excess
domain and at most one clean vertex. -/
theorem r76_r66_rigid_cancellation (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hz : (ActualClean G).card ≤ 1) :
    let L := privateCubicSupports G
    let Q := degreeClass G 7
    let W := degreeClass G 6
    let R := Q \ L
    let Wr := RigidSix G
    let W0 := W \ Wr
    edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W ≥
      6*((degreeClass G 3).card:ℤ) + edgesBetween G Wr Q + edgesBetween G W0 R := by
  classical
  dsimp only
  let L := privateCubicSupports G
  let Q := degreeClass G 7
  let W := degreeClass G 6
  let R := Q \ L
  let Wr := RigidSix G
  let W0 := W \ Wr
  have hL : L ⊆ Q := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hWr : Wr ⊆ W := filter_subset _ _
  have hrec := r76_rigid_receiver_budget hc hS hz
  have hmono := r76_edgesBetween_mono_right (G := G) (r76_receiver_full_rest hc hS) L
  change edgesBetween G L (R66Receivers G) ≤ edgesBetween G L R at hmono
  change 6*((degreeClass G 3).card:ℤ) + edgesBetween G L Wr ≤
      edgesBetween G L (R66Receivers G) at hrec
  have h1 := r76_edgesBetween_sdiff_add (G := G) hL W
  change edgesBetween G R W + edgesBetween G L W = edgesBetween G Q W at h1
  rw [edgesBetween_comm G R W,edgesBetween_comm G Q W] at h1
  have h2 := r76_edgesBetween_sdiff_add (G := G) hWr R
  change edgesBetween G W0 R + edgesBetween G Wr R = edgesBetween G W R at h2
  have h3 := r76_edgesBetween_sdiff_add (G := G) hL Wr
  change edgesBetween G R Wr + edgesBetween G L Wr = edgesBetween G Q Wr at h3
  rw [edgesBetween_comm G R Wr,edgesBetween_comm G Q Wr] at h3
  change edgesBetween G L R + edgesBetween G W Q - edgesBetween G L W ≥
    6*((degreeClass G 3).card:ℤ) + edgesBetween G Wr Q + edgesBetween G W0 R
  omega

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r76_receiver_full_rest
#print axioms Main7A2.AuditSpecial.r76_r66_rigid_cancellation
