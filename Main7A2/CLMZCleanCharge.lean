import Main7A2.CLMZLowCharge

open Main7 Finset
open scoped BigOperators

namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A clean full vertex distributes at most its unit of initial charge,
even without the exclusivity part of Proposition 3.2. -/
theorem clmzCharge_clean_nonneg {v : V}
    (h7 : G.degree v = 7) (hL : (lowHits G v).card = 0) :
    0 ≤ clmzCharge G v := by
  classical
  let U := (allParentHits G v ∪ (clmzB G).filter (G.Adj v)) ∪
    (clmzC G).filter (G.Adj v)
  have hm (w : V) : w ∈ U ↔
      G.Adj v w ∧ (w ∈ parentSet G ∨ w ∈ clmzB G ∨ w ∈ clmzC G) := by
    simp only [U,allParentHits_eq_filter,Finset.mem_union,Finset.mem_filter]
    tauto
  have hc : U.card ≤ specialHits G v := by
    have h₁ := Finset.card_union_le (allParentHits G v) ((clmzB G).filter (G.Adj v))
    have h₂ := Finset.card_union_le (allParentHits G v ∪ (clmzB G).filter (G.Adj v))
      ((clmzC G).filter (G.Adj v))
    unfold specialHits
    dsimp [U]
    omega
  have hsend : ∑ w, clmzSend G v w =
      (U.card : ℚ) * (1 / (specialHits G v : ℚ)) := by
    calc
      _ = ∑ w : V, if w ∈ U then 1 / (specialHits G v : ℚ) else 0 := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases e : G.Adj v w
        · simp [clmzSend,e,h7,hL,hm]
        · simp [clmzSend,e,hm]
      _ = _ := by
        rw [← Finset.sum_filter]
        have he : (univ.filter (fun w => w ∈ U)) = U := by ext w; simp
        rw [he,Finset.sum_const,nsmul_eq_mul]
  have hs : (∑ w, clmzSend G v w) ≤ 1 := by
    rw [hsend]
    by_cases hz : specialHits G v = 0
    · simp [hz]
    · have hpos : (0 : ℚ) < (specialHits G v : ℚ) := by
        exact_mod_cast (Nat.pos_of_ne_zero hz)
      have hle : (U.card : ℚ) ≤ (specialHits G v : ℚ) := by exact_mod_cast hc
      rw [mul_one_div]
      exact (div_le_one hpos).2 hle
  have hr : 0 ≤ ∑ w, clmzSend G w v :=
    Finset.sum_nonneg (fun w _ => clmzSend_nonneg G w v)
  unfold clmzCharge
  rw [h7]
  norm_num
  linarith

theorem clmzCharge_donor_nonneg (hc : SevenCritical G) {d : V}
    (hd : d ∈ donorSet G) : 0 ≤ clmzCharge G d := by
  obtain ⟨h7,hno⟩ := donor_degree_seven_and_no_low_neighbour hc hd
  apply clmzCharge_clean_nonneg G h7
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨e,hle⟩ := (mem_lowHits G d w).1 hw
  have h := hno w e
  omega

/-- Even before excluding adjacent parent pairs, every parent has
at least five distinct physical donor neighbours. -/
theorem parent_donor_count_ge_five (hc : SevenCritical G) {a : V}
    (ha : a ∈ parentSet G) :
    5 ≤ ((donorSet G).filter (G.Adj a)).card := by
  classical
  obtain ⟨x,hx,hxa⟩ := (mem_parentSet G a).1 ha
  let L := legsOfTwo G hx hxa
  have hfirst : L.first = a := rfl
  have hxmem : x ∈ G.neighborFinset a := (G.mem_neighborFinset a x).2 hxa.symm
  have hsub : ((G.neighborFinset a).erase x).erase L.second ⊆
      (donorSet G).filter (G.Adj a) := by
    intro w hw
    obtain ⟨hwb,hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwx,hw⟩ := Finset.mem_erase.mp hw'
    have e := (G.mem_neighborFinset a w).1 hw
    apply Finset.mem_filter.mpr
    refine ⟨(mem_donorSet G w).2 ⟨?_,?_,a,ha,e.symm⟩,e⟩
    · intro ht
      exact hwx (degree_two_unique_parent_terminal hc ((mem_twoSet G w).1 ht) hx e hxa.symm)
    · intro hp
      obtain ⟨z,hz,hzw⟩ := (mem_parentSet G w).1 hp
      by_cases he : z = x
      · subst z
        rcases L.exhaustive w hzw with h | h
        · exact e.ne (h.trans hfirst).symm
        · exact hwb h
      · exact no_interpair_edges_of_critical hc hx hz (Ne.symm he) hxa hzw e
  have hcard := Finset.card_le_card hsub
  have h₁ := Finset.card_erase_add_one hxmem
  have h₂ := Finset.card_erase_le (s := (G.neighborFinset a).erase x) (a := L.second)
  have h₃ : ((G.neighborFinset a).erase x).card ≤
      (((G.neighborFinset a).erase x).erase L.second).card + 1 := by
    by_cases h : L.second ∈ (G.neighborFinset a).erase x
    · have := Finset.card_erase_add_one h
      omega
    · rw [Finset.erase_eq_of_notMem h]
      omega
  rw [SimpleGraph.card_neighborFinset_eq_degree,parent_degree G hc ha] at h₁
  omega

/-- Parent nonnegativity in the original CLMZ system follows from
the already proved physical donor capacity (conditional on fork/kite)
and the special-centre separation. -/
theorem clmzCharge_parent_nonneg (hc : SevenCritical G)
    (sep : DonorSpecialSeparation G)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    {a : V} (ha : a ∈ parentSet G) : 0 ≤ clmzCharge G a := by
  classical
  have h5 := parent_donor_count_ge_five G hc ha
  have hs : (1 : ℚ) ≤ ∑ d ∈ (donorSet G).filter (G.Adj a),
      1 / ((allParentHits G d).card : ℚ) := by
    calc
      _ ≤ ∑ d ∈ (donorSet G).filter (G.Adj a), (1/5 : ℚ) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        have hn : (5 : ℚ) ≤ (((donorSet G).filter (G.Adj a)).card : ℚ) :=
          by exact_mod_cast h5
        linarith
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdD,had⟩ := Finset.mem_filter.mp hd
        have hle := (all_parent_hits_le_five G hc (cross d hdD) (kite d hdD)).1
        have hm : a ∈ allParentHits G d := by
          rw [allParentHits_eq_filter]
          exact Finset.mem_filter.mpr ⟨ha,had.symm⟩
        have hpos := Finset.card_pos.mpr (show (allParentHits G d).Nonempty from ⟨a,hm⟩)
        have hcases : (allParentHits G d).card = 1 ∨ (allParentHits G d).card = 2 ∨
          (allParentHits G d).card = 3 ∨ (allParentHits G d).card = 4 ∨
          (allParentHits G d).card = 5 := by omega
        rcases hcases with h | h | h | h | h <;> norm_num [h]
  have hp := clmz_parent_receipts G hc sep a ha
  linarith

end Main7A2
