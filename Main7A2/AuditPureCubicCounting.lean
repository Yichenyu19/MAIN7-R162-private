import Main7A2.AuditPureCubicClosure

open Finset
open scoped BigOperators
open Main7

namespace Main7A2.AuditParity

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeClass (i : ℕ) : Finset V := univ.filter (fun v => G.degree v = i)

@[simp] theorem mem_degreeClass (v : V) (i : ℕ) :
    v ∈ degreeClass G i ↔ G.degree v = i := by
  simp [degreeClass]

private theorem nin_card (A : Finset V) (v : V) :
    neighboursIn G A v = ((A.filter (G.Adj v)).card : ℤ) := by
  unfold neighboursIn
  rw [← Finset.sum_filter]
  simp

private theorem nin_nonneg (A : Finset V) (v : V) : 0 ≤ neighboursIn G A v := by
  rw [nin_card]
  positivity

private theorem nin_mono {A B : Finset V} (h : A ⊆ B) (v : V) :
    neighboursIn G A v ≤ neighboursIn G B v := by
  rw [nin_card, nin_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ h)

private theorem nin_le_card (A : Finset V) (v : V) :
    neighboursIn G A v ≤ (A.card : ℤ) := by
  rw [nin_card]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

private theorem nin_self_lt_card (A : Finset V) {v : V} (hv : v ∈ A) :
    neighboursIn G A v + 1 ≤ (A.card : ℤ) := by
  have hs : A.filter (G.Adj v) ⊆ A.erase v := by
    intro z hz
    obtain ⟨hzA, hzAdj⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨hzAdj.ne.symm, hzA⟩
  have hc := Finset.card_le_card hs
  have he := Finset.card_erase_add_one hv
  rw [nin_card]
  omega

private theorem nin_pos_of_adj {A : Finset V} {v z : V} (hz : z ∈ A)
    (ha : G.Adj v z) : 1 ≤ neighboursIn G A v := by
  rw [nin_card]
  have h := Finset.card_pos.mpr (show (A.filter (G.Adj v)).Nonempty from
    ⟨z, Finset.mem_filter.mpr ⟨hz,ha⟩⟩)
  omega

/-- A degree-seven neighbour count from the previously verified VAL,
with actual vertices counted once. -/
theorem full_count_val (hc : SevenCritical G) {v z : V} (e : G.Adj v z) :
    8 ≤ (G.degree z : ℤ) + neighboursIn G (degreeClass G 7) v := by
  classical
  have h := hc.vizing_adjacency e
  have hsub : (G.neighborFinset v).filter (fun u => G.degree u = 7 ∧ u ≠ z) ⊆
      (degreeClass G 7).filter (G.Adj v) := by
    intro u hu
    obtain ⟨ha,hdeg,_⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(mem_degreeClass G u 7).2 hdeg,
      (G.mem_neighborFinset v u).1 ha⟩
  have hh := Finset.card_le_card hsub
  rw [nin_card]
  omega

/-- Every nonisolated vertex of a seven-critical graph has two full neighbours. -/
theorem full_count_two (hc : SevenCritical G) {v z : V} (e : G.Adj v z) :
    2 ≤ neighboursIn G (degreeClass G 7) v := by
  classical
  have h := hc.vizing_adjacency e
  have hd := hc.max_degree_le z
  by_cases hz : G.degree z = 7
  · let A := (degreeClass G 7).filter (G.Adj v)
    have hzA : z ∈ A := Finset.mem_filter.mpr ⟨(mem_degreeClass G z 7).2 hz,e⟩
    have hs : (G.neighborFinset v).filter (fun u => G.degree u = 7 ∧ u ≠ z) ⊆ A.erase z := by
      intro u hu
      obtain ⟨ha,hu7,hne⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr
        ⟨(mem_degreeClass G u 7).2 hu7,(G.mem_neighborFinset v u).1 ha⟩⟩
    have hle := Finset.card_le_card hs
    have he := Finset.card_erase_add_one hzA
    rw [nin_card]
    change 2 ≤ (A.card : ℤ)
    omega
  · have hh := full_count_val G hc e
    omega

private theorem three_degree_partition (hd : ∀ v : V, G.degree v = 3 ∨
    G.degree v = 6 ∨ G.degree v = 7) (v : V) :
    neighboursIn G (degreeClass G 3) v + neighboursIn G (degreeClass G 6) v +
      neighboursIn G (degreeClass G 7) v = (G.degree v : ℤ) := by
  classical
  rw [← neighboursIn_univ G v]
  unfold neighboursIn degreeClass
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rcases hd z with h | h | h <;> simp [h] <;> split_ifs <;> simp_all

/-- With only cubic, six and full vertices the net charge counts exactly
the full vertices minus three times the cubic vertices. -/
theorem pure_degree_excess (hd : ∀ v : V, G.degree v = 3 ∨
    G.degree v = 6 ∨ G.degree v = 7) :
    defectSum G = ((degreeClass G 7).card : ℤ) - 3 * ((degreeClass G 3).card : ℤ) := by
  classical
  have hpoint (v : V) : (G.degree v : ℤ) - 6 =
      (if G.degree v = 7 then (1 : ℤ) else 0) -
      3 * (if G.degree v = 3 then (1 : ℤ) else 0) := by
    rcases hd v with h | h | h <;> simp [h]
  unfold defectSum
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
  simp [degreeClass]

/-- Pure cubic supports and clean vertices are defined from the actual
degree classes and actual physical adjacency; no choice of labels. -/
def cubicSupports : Finset V :=
  (degreeClass G 7).filter (fun v => 0 < neighboursIn G (degreeClass G 3) v)

def cleanFull : Finset V := degreeClass G 7 \ cubicSupports G

private theorem support_subset : cubicSupports G ⊆ degreeClass G 7 :=
  Finset.filter_subset _ _

private theorem support_union_clean :
    cubicSupports G ∪ cleanFull G = degreeClass G 7 := by
  ext v
  simp only [cleanFull, Finset.mem_union, Finset.mem_sdiff]
  have hs : v ∈ cubicSupports G → v ∈ degreeClass G 7 := fun h => support_subset G h
  tauto

private theorem support_clean_disjoint : Disjoint (cubicSupports G) (cleanFull G) := by
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  exact (Finset.mem_sdiff.mp hv').2 hv

/-- The physical private-support condition gives |L|=3g, by double
counting actual edges. All cubic neighbours must be full. -/
theorem cubic_support_card
    (cubic_full : ∀ x y : V, G.degree x = 3 → G.Adj x y → G.degree y = 7)
    (private_support : ∀ y : V, G.degree y = 7 →
      neighboursIn G (degreeClass G 3) y ≤ 1) :
    (cubicSupports G).card = 3 * (degreeClass G 3).card := by
  classical
  let C := degreeClass G 3
  let Q := degreeClass G 7
  have hc (x : V) (hx : x ∈ C) : neighboursIn G Q x = 3 := by
    have he : Q.filter (G.Adj x) = G.neighborFinset x := by
      ext y
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2,fun h => ⟨(mem_degreeClass G y 7).2
        (cubic_full x y ((mem_degreeClass G x 3).1 hx) h),h⟩⟩
    rw [nin_card, he, SimpleGraph.card_neighborFinset_eq_degree,
      (mem_degreeClass G x 3).1 hx]
    norm_num
  have hleft : edgesBetween G C Q = 3 * (C.card : ℤ) := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hc]
    simp [mul_comm]
  have hr (y : V) (hy : y ∈ Q) : neighboursIn G C y =
      if y ∈ cubicSupports G then 1 else 0 := by
    have hn := nin_nonneg G C y
    have hp := private_support y ((mem_degreeClass G y 7).1 hy)
    change neighboursIn G C y ≤ 1 at hp
    have he : y ∈ cubicSupports G ↔ 0 < neighboursIn G C y := by
      simp [cubicSupports, C, Q] at hy ⊢
      exact fun _ => hy
    by_cases hm : y ∈ cubicSupports G
    · rw [if_pos hm]
      have hpos := he.mp hm
      omega
    · rw [if_neg hm]
      have hnot : ¬ 0 < neighboursIn G C y := fun h => hm (he.mpr h)
      exact le_antisymm (le_of_not_gt hnot) hn
  have hright : edgesBetween G Q C = ((cubicSupports G).card : ℤ) := by
    unfold edgesBetween
    rw [Finset.sum_congr rfl hr, ← Finset.sum_filter]
    have he : Q.filter (fun y => y ∈ cubicSupports G) = cubicSupports G := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨support_subset G h,h⟩⟩
    rw [he]
    simp
  rw [edgesBetween_comm G C Q] at hleft
  change (cubicSupports G).card = 3 * C.card
  omega

private theorem no_cubic_neighbour_of_six
    (cubic_full : ∀ x y : V, G.degree x = 3 → G.Adj x y → G.degree y = 7)
    {w : V} (hw : w ∈ degreeClass G 6) :
    neighboursIn G (degreeClass G 3) w = 0 := by
  rw [nin_card]
  have h : (degreeClass G 3).filter (G.Adj w) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hx
    have h7 := cubic_full x w ((mem_degreeClass G x 3).1 hx) ha.symm
    have h6 := (mem_degreeClass G w 6).1 hw
    omega
  rw [h]
  simp

private theorem support_has_at_most_one_six (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    {y : V} (hy : y ∈ cubicSupports G) :
    neighboursIn G (degreeClass G 6) y ≤ 1 := by
  have hy' := Finset.mem_filter.mp hy
  have hpos := hy'.2
  rw [nin_card] at hpos
  have hn : 0 < ((degreeClass G 3).filter (G.Adj y)).card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hn
  obtain ⟨hx3,e⟩ := Finset.mem_filter.mp hx
  have hval := full_count_val G hc e
  have h3 := (mem_degreeClass G x 3).1 hx3
  have h7 := (mem_degreeClass G y 7).1 hy'.1
  have hp := three_degree_partition G hd y
  have h1 := nin_pos_of_adj G hx3 e
  omega

/-- A2 pure-cubic counting reduction. The only unformalized colouring
inputs are the private cubic supports and the two clean receivers
(CLMZ / A2 Cor. D.4). All counts, VAL, and the final parity contradiction
are on the same actual graph. -/
theorem pure_cubic_counting_impossible (hc : SevenCritical G)
    (hd : ∀ v : V, G.degree v = 3 ∨ G.degree v = 6 ∨ G.degree v = 7)
    (hS : defectSum G ≤ 2)
    (cubic_full : ∀ x y : V, G.degree x = 3 → G.Adj x y → G.degree y = 7)
    (private_support : ∀ y : V, G.degree y = 7 →
      neighboursIn G (degreeClass G 3) y ≤ 1)
    (receivers : ∀ y ∈ cubicSupports G, 2 ≤ neighboursIn G (cleanFull G) y) :
    False := by
  classical
  let C := degreeClass G 3
  let W := degreeClass G 6
  let Q := degreeClass G 7
  let L := cubicSupports G
  let Z := cleanFull G
  have hL : L.card = 3 * C.card := cubic_support_card G cubic_full private_support
  have hQ : (Q.card : ℤ) ≤ 3 * (C.card : ℤ) + 2 := by
    have he := pure_degree_excess G hd
    change defectSum G = (Q.card : ℤ) - 3 * (C.card : ℤ) at he
    omega
  have hsplit : L.card + Z.card = Q.card := by
    rw [← Finset.card_union_of_disjoint (support_clean_disjoint G), support_union_clean G]
  have hZ : Z.card ≤ 2 := by omega
  have hLZ : 2 * (L.card : ℤ) ≤ edgesBetween G L Z := by
    unfold edgesBetween
    have h := Finset.sum_le_sum (s := L) (fun y hy => receivers y hy)
    simpa [mul_comm] using h
  have hZL : edgesBetween G Z L ≤ 7 * (Z.card : ℤ) := by
    unfold edgesBetween
    calc
      _ ≤ ∑ z ∈ Z, (7 : ℤ) := by
        apply Finset.sum_le_sum
        intro z hz
        have he := nin_mono G (Finset.subset_univ L) z
        rw [neighboursIn_univ] at he
        have hz7 := (mem_degreeClass G z 7).1 (Finset.mem_sdiff.mp hz).1
        omega
      _ = _ := by simp [mul_comm]
  rw [edgesBetween_comm G Z L] at hZL
  have hgmax : C.card ≤ 2 := by omega
  have hQmin : 3 ≤ Q.card := by
    obtain ⟨v,hv⟩ := hc.has_degree_seven
    have hvQ : v ∈ Q := (mem_degreeClass G v 7).2 hv
    have hn : 0 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hv]
      decide
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hn
    have h2 := full_count_two G hc ((G.mem_neighborFinset v z).1 hz)
    have hlt := nin_self_lt_card G Q hvQ
    change 2 ≤ neighboursIn G Q v at h2
    omega
  have hgpos : 0 < C.card := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hgpos
  have hx3 := (mem_degreeClass G x 3).1 hx
  have hn : 0 < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree,hx3]
    decide
  obtain ⟨y,hy⟩ := Finset.card_pos.mp hn
  have e := (G.mem_neighborFinset x y).1 hy
  have hyQ : y ∈ Q := (mem_degreeClass G y 7).2 (cubic_full x y hx3 e)
  have hval := full_count_val G hc e.symm
  have hself := nin_self_lt_card G Q hyQ
  change 8 ≤ (G.degree x : ℤ) + neighboursIn G Q y at hval
  have hg : C.card = 2 := by omega
  have hZexact : Z.card = 2 := by omega
  have hf : edgesBetween G L W ≤ 6 := by
    unfold edgesBetween
    have he := Finset.sum_le_sum (s := L) (fun y hy => support_has_at_most_one_six G hc hd hy)
    have hcard : L.card = 6 := by omega
    simpa [hcard] using he
  have hZjoint : edgesBetween G Z L + edgesBetween G Z W ≤ 14 := by
    unfold edgesBetween
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ z ∈ Z, (7 : ℤ) := by
        apply Finset.sum_le_sum
        intro z hz
        have hn := nin_mono G (support_subset G) z
        have hp := three_degree_partition G hd z
        have hnon := nin_nonneg G C z
        have hz7 := (mem_degreeClass G z 7).1 (Finset.mem_sdiff.mp hz).1
        change neighboursIn G L z ≤ neighboursIn G Q z at hn
        change neighboursIn G C z + neighboursIn G W z + neighboursIn G Q z = _ at hp
        omega
      _ = _ := by simp [hZexact]
  rw [edgesBetween_comm G Z L] at hZjoint
  have hZW : edgesBetween G Z W ≤ 2 := by omega
  have hI : edgesBetween G W Q ≤ 8 := by
    rw [edgesBetween_comm G W Q]
    change edgesBetween G (degreeClass G 7) W ≤ 8
    rw [← support_union_clean G]
    change edgesBetween G (L ∪ Z) W ≤ 8
    unfold edgesBetween
    rw [Finset.sum_union (support_clean_disjoint G)]
    exact add_le_add hf hZW |>.trans (by decide)
  have hWlower (b : ℤ) (hb : ∀ w ∈ W, b ≤ neighboursIn G Q w) :
      b * (W.card : ℤ) ≤ edgesBetween G W Q := by
    unfold edgesBetween
    calc
      _ = ∑ w ∈ W, b := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hb
  have h2W : ∀ w ∈ W, 2 ≤ neighboursIn G Q w := by
    intro w hw
    have hw6 := (mem_degreeClass G w 6).1 hw
    have hn : 0 < (G.neighborFinset w).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree,hw6]
      decide
    obtain ⟨z,hz⟩ := Finset.card_pos.mp hn
    exact full_count_two G hc ((G.mem_neighborFinset w z).1 hz)
  have h2 := hWlower 2 h2W
  have hw4 : W.card ≤ 4 := by omega
  have hWcap (w : V) (hw : w ∈ W) :
      (7 : ℤ) - (W.card : ℤ) ≤ neighboursIn G Q w := by
    have hp := three_degree_partition G hd w
    have hzero := no_cubic_neighbour_of_six G cubic_full hw
    have hself := nin_self_lt_card G W hw
    have hw6 := (mem_degreeClass G w 6).1 hw
    change neighboursIn G C w + neighboursIn G W w + neighboursIn G Q w = _ at hp
    change neighboursIn G C w = 0 at hzero
    omega
  have h3 := hWlower 3 (fun w hw => by have hh := hWcap w hw; omega)
  have hw2 : W.card ≤ 2 := by omega
  have h5 := hWlower 5 (fun w hw => by have hh := hWcap w hw; omega)
  have hw1 : W.card ≤ 1 := by omega
  obtain ⟨u,v,huv,huvC⟩ := Finset.card_eq_two.mp hg
  have huC : u ∈ C := by rw [huvC]; simp
  have hvC : v ∈ C := by rw [huvC]; simp
  have hu3 := (mem_degreeClass G u 3).1 huC
  have hv3 := (mem_degreeClass G v 3).1 hvC
  have hn3 (z : V) (hzu : z ≠ u) (hzv : z ≠ v) : G.degree z ≠ 3 := by
    intro h
    have hz : z ∈ C := (mem_degreeClass G z 3).2 h
    rw [huvC] at hz
    simpa [hzu,hzv] using hz
  apply pure_cubic_structure_impossible hc huv hu3 hv3
  by_cases hW : W.Nonempty
  · obtain ⟨w,hw⟩ := hW
    have hw6 := (mem_degreeClass G w 6).1 hw
    right
    refine ⟨w,hw6,?_⟩
    intro z hzu hzv hzw
    rcases hd z with h | h | h
    · exact (hn3 z hzu hzv h).elim
    · have hzW : z ∈ W := (mem_degreeClass G z 6).2 h
      exact (hzw (Finset.card_le_one.mp hw1 z hzW w hw)).elim
    · exact h
  · left
    intro z hzu hzv
    rcases hd z with h | h | h
    · exact (hn3 z hzu hzv h).elim
    · exact (hW ⟨z,(mem_degreeClass G z 6).2 h⟩).elim
    · exact h

end Main7A2.AuditParity

#print axioms Main7A2.AuditParity.full_count_val
#print axioms Main7A2.AuditParity.full_count_two
#print axioms Main7A2.AuditParity.pure_degree_excess
#print axioms Main7A2.AuditParity.cubic_support_card
#print axioms Main7A2.AuditParity.pure_cubic_counting_impossible
