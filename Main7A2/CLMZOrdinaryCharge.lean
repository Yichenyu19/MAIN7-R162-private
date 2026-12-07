import Main7A2.CLMZCleanCharge
import Main7A2.AuditSpecialDoubleCubic
open Main7 Finset
open scoped BigOperators
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

theorem critical_adj_degree_sum (hc : SevenCritical G) {v w : V}
    (e : G.Adj v w) : 9 ≤ G.degree v + G.degree w := by
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  exact φ.adj_degree_sum_ge e hc.no_seven_colour

theorem critical_min_degree_two (hc : SevenCritical G) (v : V) :
    2 ≤ G.degree v := by
  classical
  by_contra hn
  have hnone (w : V) : ¬ G.Adj v w := by
    intro e
    have h := critical_adj_degree_sum G hc e
    have hw := hc.max_degree_le w
    omega
  obtain ⟨w,hw⟩ := hc.has_degree_seven
  have hne : v ≠ w := by intro h; rw [h,hw] at hn; omega
  have hreach : G.Reachable v w := hc.connected.preconnected v w
  have hclosed {z : V} (h : Relation.ReflTransGen G.Adj v z) : z = v := by
    induction h with
    | refl => rfl
    | tail _ e ih => subst_vars; exact False.elim (hnone _ e)
  exact hne (hclosed ((G.reachable_iff_reflTransGen v w).1 hreach)).symm

/-- VAL pays for low-neighbour capacity directly on actual finite sets. -/
theorem full_lowHits_bound (hc : SevenCritical G) {v w : V}
    (hv : G.degree v = 7) (e : G.Adj v w) :
    (lowHits G v).card + 1 ≤ G.degree w := by
  classical
  let F := (G.neighborFinset v).filter (fun z => G.degree z = 7 ∧ z ≠ w)
  have hval : 8 ≤ G.degree w + F.card := hc.vizing_adjacency e
  have hdis : Disjoint (lowHits G v) F := by
    apply Finset.disjoint_left.mpr
    intro z hz hf
    have hL := ((mem_lowHits G v z).1 hz).2
    have hF := (Finset.mem_filter.mp hf).2.1
    omega
  have hs : lowHits G v ∪ F ⊆ G.neighborFinset v := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact (G.mem_neighborFinset v z).2 ((mem_lowHits G v z).1 h).1
    · exact (Finset.mem_filter.mp h).1
  have hcard := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hdis,SimpleGraph.card_neighborFinset_eq_degree,hv] at hcard
  omega

theorem full_low_payment (hc : SevenCritical G) {v w : V}
    (hv : G.degree v = 7) (e : G.Adj v w)
    (hw : G.degree w = 4 ∨ G.degree w = 5) :
    clmzSend G v w = 1 / ((lowHits G v).card : ℚ) := by
  classical
  have hm : w ∈ lowHits G v := (mem_lowHits G v w).2 ⟨e,by omega⟩
  have hne := Nat.ne_of_gt (Finset.card_pos.mpr ⟨w,hm⟩)
  rcases hw with h | h <;> simp [clmzSend,e,hv,h,hne]

/-- A full vertex outside A,C cannot spend more than one unit. -/
theorem ordinary_full_nonneg (hc : SevenCritical G) {v : V}
    (hv : G.degree v = 7) (hA : v ∉ parentSet G) (hC : v ∉ clmzC G) :
    0 ≤ clmzCharge G v := by
  classical
  by_cases h0 : (lowHits G v).card = 0
  · exact clmzCharge_clean_nonneg G hv h0
  have hsend (w : V) : clmzSend G v w =
      if w ∈ lowHits G v then 1 / ((lowHits G v).card : ℚ) else 0 := by
    by_cases e : G.Adj v w
    · have h2 : G.degree w ≠ 2 := by
        intro h
        exact hA ((mem_parentSet G v).2 ⟨w,h,e.symm⟩)
      have hwmin := critical_min_degree_two G hc w
      by_cases hm : w ∈ lowHits G v
      · have hle := ((mem_lowHits G v w).1 hm).2
        by_cases h3 : G.degree w = 3
        · have he : lowHits G v = {w} := by
            ext z
            rw [mem_lowHits,Finset.mem_singleton]
            constructor
            · rintro ⟨ez,hz⟩
              by_contra hn
              exact hC ((mem_clmzC G v).2 ⟨hv,w,z,Ne.symm hn,e,h3,ez,hz⟩)
            · rintro rfl
              exact ⟨e,by omega⟩
          simp [clmzSend,e,hv,h3,he,hm]
        · have h45 : G.degree w = 4 ∨ G.degree w = 5 := by omega
          rw [if_pos hm,full_low_payment G hc hv e h45]
      · have hgt : 5 < G.degree w := by
          by_contra hn
          exact hm ((mem_lowHits G v w).2 ⟨e,by omega⟩)
        have h3 : G.degree w ≠ 3 := by omega
        have h4 : G.degree w ≠ 4 := by omega
        have h5 : G.degree w ≠ 5 := by omega
        simp [clmzSend,e,hv,h0,hm,h2,h3,h4,h5]
    · have hm : w ∉ lowHits G v := fun h => e ((mem_lowHits G v w).1 h).1
      simp [clmzSend,e,hm]
  have hs : (∑ w, clmzSend G v w) = 1 := by
    simp_rw [hsend]
    rw [← Finset.sum_filter]
    have he : (univ.filter (fun w => w ∈ lowHits G v)) = lowHits G v := by ext w; simp
    rw [he,Finset.sum_const,nsmul_eq_mul]
    have hn : ((lowHits G v).card : ℚ) ≠ 0 := by exact_mod_cast h0
    field_simp
  have hr : 0 ≤ ∑ w, clmzSend G w v := Finset.sum_nonneg (fun w _ => clmzSend_nonneg G w v)
  unfold clmzCharge
  rw [hv,hs]
  norm_num
  exact hr

/-- On any actual 5--7 edge, the return payment from the five
vertex is exactly 1/8 if and only if the full endpoint is C. -/
theorem five_to_full_payment {x y : V} (hx : G.degree x = 5)
    (hy : G.degree y = 7) (e : G.Adj x y) :
    clmzSend G x y = if y ∈ clmzC G then 1/8 else 0 := by
  classical
  simp [clmzSend,e,hx,hy]

/-- Uniform physical net credit on a 5--7 edge, including R4. -/
theorem five_full_net_ge_quarter (hc : SevenCritical G) {x y : V}
    (hx : G.degree x = 5) (hy : G.degree y = 7) (e : G.Adj x y) :
    (1:ℚ)/4 ≤ clmzSend G y x - clmzSend G x y := by
  classical
  rw [five_to_full_payment G hx hy e,full_low_payment G hc hy e.symm (Or.inr hx)]
  have hcap := full_lowHits_bound G hc hy e.symm
  have hm := (mem_lowHits G y x).2 ⟨e.symm,by omega⟩
  have hp := Finset.card_pos.mpr (show (lowHits G y).Nonempty from ⟨x,hm⟩)
  by_cases hC : y ∈ clmzC G
  · obtain ⟨_,u,z,huz,eyu,hu,eyz,hz⟩ := (mem_clmzC G y).1 hC
    have hc' := full_lowHits_bound G hc hy eyu
    have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 := by omega
    rcases hcases with h | h <;> norm_num [hC,h]
  · have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 ∨
        (lowHits G y).card = 3 ∨ (lowHits G y).card = 4 := by omega
    rcases hcases with h | h | h | h <;> norm_num [hC,h]

theorem five_full_net_ge_third (hc : SevenCritical G) {x y : V}
    (hx : G.degree x = 5) (hy : G.degree y = 7) (e : G.Adj x y)
    (hcap : (lowHits G y).card ≤ 3) :
    (1:ℚ)/3 ≤ clmzSend G y x - clmzSend G x y := by
  classical
  rw [five_to_full_payment G hx hy e,full_low_payment G hc hy e.symm (Or.inr hx)]
  have hm := (mem_lowHits G y x).2 ⟨e.symm,by omega⟩
  have hp := Finset.card_pos.mpr (show (lowHits G y).Nonempty from ⟨x,hm⟩)
  by_cases hC : y ∈ clmzC G
  · obtain ⟨_,u,z,huz,eyu,hu,eyz,hz⟩ := (mem_clmzC G y).1 hC
    have hc' := full_lowHits_bound G hc hy eyu
    have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 := by omega
    rcases hcases with h | h <;> norm_num [hC,h]
  · have hcases : (lowHits G y).card = 1 ∨ (lowHits G y).card = 2 ∨
        (lowHits G y).card = 3 := by omega
    rcases hcases with h | h | h <;> norm_num [hC,h]

end Main7A2
