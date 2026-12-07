import Main7A2.AuditR95TripleClosed
open Main7 Finset Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem r96_marked_five_third (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x s : V} (hx : G.degree x = 5) (hs : G.degree s = 6) (e : G.Adj x s) :
    (1/3:ℚ) ≤ clmzCharge G x := by
  classical
  by_cases h : ∃ y, G.Adj x y ∧ G.degree y = 5
  · obtain ⟨y,ey,hy⟩ := h
    linarith [r94_adjacent_five_half hc hS ey.symm hy hx]
  have hn4 : ∀ v, G.Adj x v → G.degree v ≠ 4 :=
    fun v ev hv => r44c_no_tight45 G hc hS hv hx ev.symm
  have hn5 : ∀ v, G.Adj x v → G.degree v ≠ 5 := fun v ev hv => h ⟨v,ev,hv⟩
  have hpart := r68_five_six_full_partition hc hx hn4 hn5
  have hm : s ∈ (G.neighborFinset x).filter (fun v => G.degree v = 6) :=
    mem_filter.mpr ⟨(G.mem_neighborFinset x s).2 e,hs⟩
  have hpos := card_pos.mpr ⟨s,hm⟩
  have hl := r68_independent_five_charge_levels hc (r67_C_empty_low_excess hc hS) hx hn4 hn5
  dsimp only at hl
  rcases hl with h | h | h
  · omega
  · exact h.2
  · linarith [h.2]

theorem r96_private_five_half (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    {x w : V} (hx : G.degree x = 5) (hw : w ∈ fullNeighbours G x)
    (hpriv : (lowHits G w).card = 1) : (1/2:ℚ) ≤ clmzCharge G x := by
  classical
  let F := fullNeighbours G x
  let B := F.erase w
  have hf := five_full_count_ge_two_R41 hc hx
  have hn4 : ∀ v, G.Adj x v → G.degree v ≠ 4 :=
    fun v ev hv => r44c_no_tight45 G hc hS hv hx ev.symm
  have hsub : ({w}:Finset V) ∪ B = F := by
    rw [singleton_union]
    exact insert_erase hw
  have hd : Disjoint ({w}:Finset V) B := by simp [B]
  have h1 : ∀ v ∈ ({w}:Finset V), (1:ℚ) ≤ clmzNet G x v := by
    intro v hv
    rw [mem_singleton] at hv
    subst v
    obtain ⟨e,h7⟩ := (mem_fullNeighbours G x w).1 hw
    rw [five_full_private_net G hc hx h7 e hpriv]
  have hother : ∀ v ∉ ({w}:Finset V) ∪ B, 0 ≤ clmzNet G x v := by
    intro v hv
    exact five_net_outside_full_nonneg G hx hn4 (by rwa [hsub] at hv)
  by_cases h2 : F.card = 2
  · have hB : ∀ v ∈ B, (1:ℚ) ≤ clmzNet G x v := by
      intro v hv
      have hvF := (mem_erase.mp hv).2
      obtain ⟨e,h7⟩ := (mem_fullNeighbours G x v).1 hvF
      have hL := five_two_full_all_private hc hx h2 hn4 v hvF
      rw [five_full_private_net G hc hx h7 e (by rw [hL,card_singleton])]
    have h := clmzCharge_lower_disjoint G x {w} B hd 1 1 h1 hB hother
    have hBcard : B.card = 1 := by dsimp [B]; rw [card_erase_of_mem hw,h2]
    rw [hx,card_singleton,hBcard] at h
    norm_num at h
    linarith
  · have hB : ∀ v ∈ B, (1/4:ℚ) ≤ clmzNet G x v := by
      intro v hv
      obtain ⟨e,h7⟩ := (mem_fullNeighbours G x v).1 (mem_erase.mp hv).2
      exact five_full_net_ge_quarter G hc hx h7 e
    have h := clmzCharge_lower_disjoint G x {w} B hd 1 (1/4) h1 hB hother
    have hBcard : 2 ≤ B.card := by
      dsimp [B]
      rw [card_erase_of_mem hw]
      change 2 ≤ F.card at hf
      change 2 ≤ F.card - 1
      omega
    have hBq : (2:ℚ) ≤ B.card := by exact_mod_cast hBcard
    rw [hx,card_singleton] at h
    norm_num at h
    linarith

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.r96_marked_five_third
#print axioms Main7A2.AuditSpecial.r96_private_five_half
