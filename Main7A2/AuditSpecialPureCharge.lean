import Main7A2.AuditSpecialCleanFive

open Finset Main7 Main7A2.AuditParity
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- This is the remaining donor exclusivity contract, not a new axiom. -/
def PureCleanExclusive (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ w : V, G.degree w = 7 → (lowHits G w).card = 0 → specialHits G w ≤ 1

theorem pure_lowHits_bound (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {v : V} (hne : (lowHits G v).Nonempty) :
    (lowHits G v).card + 5 ≤ G.degree v := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨e,hxle⟩ := (mem_lowHits G v x).1 hx
  have hx3 : G.degree x = 3 := by rcases hd x with h | h | h <;> omega
  let A := (G.neighborFinset v).filter (fun w => G.degree w = 7 ∧ w ≠ x)
  have ha := hc.vizing_adjacency e
  change 8 ≤ G.degree x + A.card at ha
  have hdis : Disjoint A (lowHits G v) := by
    apply Finset.disjoint_left.mpr
    intro w hw hl
    have h7 := (mem_filter.mp hw).2.1
    have hlow := ((mem_lowHits G v w).1 hl).2
    omega
  have hsub : A ∪ lowHits G v ⊆ G.neighborFinset v := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact (mem_filter.mp h).1
    · exact (G.mem_neighborFinset v w).2 ((mem_lowHits G v w).1 h).1
  have h := card_le_card hsub
  rw [card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree] at h
  omega

/-- All outgoing payments of a nonclean high vertex in the pure domain
are precisely one unit on each actual cubic incidence. -/
theorem pure_nonclean_send (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {v : V} (hv : G.degree v = 6 ∨ G.degree v = 7)
    (hne : (lowHits G v).card ≠ 0) (w : V) :
    clmzSend G v w = if w ∈ lowHits G v then 1 else 0 := by
  classical
  by_cases e : G.Adj v w
  · have hm : w ∈ lowHits G v ↔ G.degree w = 3 := by
      rw [mem_lowHits]
      rcases hd w with h | h | h <;> simp [e,h]
    rw [if_congr hm rfl rfl]
    rcases hv with h6 | h7 <;> rcases hd w with h3 | h6' | h7' <;>
      simp_all [clmzSend]
  · have hn : w ∉ lowHits G v := fun h => e ((mem_lowHits G v w).1 h).1
    simp [clmzSend,e,hn]

theorem pure_nonclean_total_send
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {v : V} (hv : G.degree v = 6 ∨ G.degree v = 7)
    (hne : (lowHits G v).card ≠ 0) :
    (∑ w, clmzSend G v w) = ((lowHits G v).card : ℚ) := by
  classical
  simp_rw [pure_nonclean_send hd hv hne]
  rw [← Finset.sum_filter]
  have he : (univ.filter fun w => w ∈ lowHits G v) = lowHits G v := by ext w; simp
  rw [he]
  simp

/-- Under the physical uniqueness contract, every clean donor pays
one full unit to its actual B or C neighbour. -/
theorem pure_clean_send_one (hex : PureCleanExclusive G)
    {w v : V} (hw : G.degree w = 7) (hL : (lowHits G w).card = 0)
    (e : G.Adj w v) (hv : v ∈ clmzB G ∨ v ∈ clmzC G) :
    clmzSend G w v = 1 := by
  classical
  have hpos : 0 < specialHits G w := by
    rcases hv with hb | hc
    · have hmem : v ∈ (clmzB G).filter (G.Adj w) := mem_filter.mpr ⟨hb,e⟩
      have hp := card_pos.mpr (show ((clmzB G).filter (G.Adj w)).Nonempty from ⟨v,hmem⟩)
      unfold specialHits
      omega
    · have hmem : v ∈ (clmzC G).filter (G.Adj w) := mem_filter.mpr ⟨hc,e⟩
      have hp := card_pos.mpr (show ((clmzC G).filter (G.Adj w)).Nonempty from ⟨v,hmem⟩)
      unfold specialHits
      omega
  have hOne : specialHits G w = 1 := by have h := hex w hw hL; omega
  have hp : v ∈ parentSet G ∨ v ∈ clmzB G ∨ v ∈ clmzC G := .inr hv
  rcases hv with hb | hc
  · simp [clmzSend,e,hw,hL,hOne,hb]
  · simp [clmzSend,e,hw,hL,hOne,hc]

private theorem cleanFull_to_clmz
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {w : V} (hw : w ∈ cleanFull G) :
    G.degree w = 7 ∧ (lowHits G w).card = 0 := by
  classical
  obtain ⟨hQ,hL⟩ := mem_sdiff.mp hw
  have h7 := (mem_degreeClass G w 7).1 hQ
  refine ⟨h7,card_eq_zero.mpr ?_⟩
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨e,hle⟩ := (mem_lowHits G w z).1 hz
  have h3 : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
  have hzC := (mem_degreeClass G z 3).2 h3
  have hp : 0 < neighboursIn G (degreeClass G 3) w := by
    unfold neighboursIn
    calc
      0 < (if G.Adj w z then (1 : ℤ) else 0) := by simp [e]
      _ ≤ ∑ u ∈ degreeClass G 3, if G.Adj w u then (1 : ℤ) else 0 :=
        Finset.single_le_sum (f := fun u => if G.Adj w u then (1 : ℤ) else 0)
          (fun u _ => by split_ifs <;> omega) hzC
  exact hL (mem_filter.mpr ⟨hQ,hp⟩)

private theorem recv_ge_card (D : Finset V) (v : V)
    (h : ∀ w ∈ D, clmzSend G w v = 1) :
    (D.card : ℚ) ≤ ∑ w, clmzSend G w v := by
  calc
    _ = ∑ w ∈ D, clmzSend G w v := by
      rw [show (∑ w ∈ D, clmzSend G w v) = ∑ _w ∈ D, (1 : ℚ) from
        Finset.sum_congr rfl h]
      simp
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun w _ _ => clmzSend_nonneg G w v)

theorem pure_B_charge_ge_two (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) {v : V} (hb : v ∈ clmzB G) :
    2 ≤ clmzCharge G v := by
  classical
  obtain ⟨hv,x,e,hx⟩ := (mem_clmzB G v).1 hb
  have hlow : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e,by omega⟩
  have hne := card_ne_zero.mpr (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hbound := pure_lowHits_bound hc hd (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hsend := pure_nonclean_total_send hd (.inl hv) hne
  let D := (cleanFull G).filter (G.Adj v)
  have hD : 3 ≤ D.card := by
    have h := cubic_six_three_clean hc e.symm hx hv
    unfold neighboursIn at h
    rw [← Finset.sum_filter] at h
    change 3 ≤ (∑ _w ∈ D, (1 : ℤ)) at h
    simp at h
    omega
  have hrecv := recv_ge_card D v (fun w hw => by
    obtain ⟨hwc,evw⟩ := mem_filter.mp hw
    obtain ⟨hw7,hL⟩ := cleanFull_to_clmz hd hwc
    exact pure_clean_send_one hex hw7 hL evw.symm (.inl hb))
  have hq : (3 : ℚ) ≤ (D.card : ℚ) := by exact_mod_cast hD
  have hcard : (lowHits G v).card = 1 := by omega
  unfold clmzCharge
  rw [hv,hsend,hcard]
  norm_num
  linarith

theorem pure_C_charge_ge_four (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hex : PureCleanExclusive G) {v : V} (hb : v ∈ clmzC G) :
    4 ≤ clmzCharge G v := by
  classical
  obtain ⟨hv,x,z,hxz,e,hx,f,hzle⟩ := (mem_clmzC G v).1 hb
  have hz : G.degree z = 3 := by rcases hd z with h | h | h <;> omega
  have hlow : x ∈ lowHits G v := (mem_lowHits G v x).2 ⟨e,by omega⟩
  have hne := card_ne_zero.mpr (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hbound := pure_lowHits_bound hc hd (show (lowHits G v).Nonempty from ⟨x,hlow⟩)
  have hsend := pure_nonclean_total_send hd (.inr hv) hne
  obtain ⟨D,hD,hdata⟩ := double_cubic_five_clean hc hd e.symm hx hv hz hxz.symm f
  have hrecv := recv_ge_card D v (fun w hw => by
    obtain ⟨evw,hw7,hL⟩ := hdata w hw
    exact pure_clean_send_one hex hw7 hL evw.symm (.inr hb))
  have hcard : ((lowHits G v).card : ℚ) ≤ 2 := by
    exact_mod_cast (show (lowHits G v).card ≤ 2 by omega)
  rw [hD] at hrecv
  unfold clmzCharge
  rw [hv,hsend]
  norm_num at hrecv ⊢
  linarith

end Main7A2.AuditSpecial

#print axioms Main7A2.AuditSpecial.pure_lowHits_bound
#print axioms Main7A2.AuditSpecial.pure_nonclean_send
#print axioms Main7A2.AuditSpecial.pure_nonclean_total_send
#print axioms Main7A2.AuditSpecial.pure_clean_send_one
#print axioms Main7A2.AuditSpecial.pure_B_charge_ge_two
#print axioms Main7A2.AuditSpecial.pure_C_charge_ge_four
