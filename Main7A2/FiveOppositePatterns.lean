import Main7A2.FiveDonorCounting

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The two physical parent neighbourhoods have equal cardinalities.
A donor seeing only the first therefore implies one seeing only the second. -/
theorem opposite_single_exists (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {x d : V} (hx : G.degree x = 2) (L : TerminalLegs G x)
    (hd : d ∈ donorSet G) (hda : G.Adj d L.first)
    (hsingle : ¬ DonorDouble G d x) :
    ∃ e ∈ donorSet G, G.Adj e L.second ∧ ¬ G.Adj e L.first := by
  classical
  let A := (donorSet G).filter (G.Adj L.first)
  let B := (donorSet G).filter (G.Adj L.second)
  have ha := parent_donor_count G hc independent
    ((mem_parentSet G L.first).2 ⟨x,hx,L.e₁⟩)
  have hb := parent_donor_count G hc independent
    ((mem_parentSet G L.second).2 ⟨x,hx,L.e₂⟩)
  have hA : d ∈ A := Finset.mem_filter.mpr ⟨hd,hda.symm⟩
  have hB : d ∉ B := by
    intro h
    have hdb := (Finset.mem_filter.mp h).2.symm
    apply hsingle
    intro p hp
    rcases L.exhaustive p hp with h' | h'
    · simpa only [h'] using hda
    · simpa only [h'] using hdb
  by_contra hn
  have hsub : B ⊆ A := by
    intro e he
    obtain ⟨heD,hbe⟩ := Finset.mem_filter.mp he
    by_contra h
    exact hn ⟨e,heD,hbe.symm,fun hae => h (Finset.mem_filter.mpr ⟨heD,hae.symm⟩)⟩
  have heq : B = A := Finset.eq_of_subset_of_card_le hsub (by change A.card ≤ B.card; simp [A,B,ha,hb])
  exact hB (heq.symm ▸ hA)

/-- A non-double terminal met by a five-parent donor is its unique
single terminal. -/
theorem five_pattern_at_single {e y k l x : V} (Q : FiveDonorPattern G e y k l)
    (hm : x ∈ metTerminals G e) (hn : ¬ DonorDouble G e x) :
    FiveDonorPattern G e x k l := by
  rw [Q.met_eq] at hm
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with rfl | h | h
  · exact Q
  · exact False.elim (hn (h.symm ▸ Q.double_i))
  · exact False.elim (hn (h.symm ▸ Q.double_j))

/-- In the saturated case there are actual opposite single donors
with disjoint double pairs, covering all five terminals. -/
theorem five_opposite_patterns (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hall : fiveDonors G = donorSet G)
    {d x i j : V} (hd : d ∈ donorSet G) (P : FiveDonorPattern G d x i j)
    (L : TerminalLegs G x) (hda : G.Adj d L.first) :
    ∃ e k l, e ∈ donorSet G ∧ G.Adj e L.second ∧
      FiveDonorPattern G e x k l ∧
      i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by
  have hx := P.met_degree P.met_x
  obtain ⟨e,he,heb,hea⟩ := opposite_single_exists G hc independent hx L hd hda P.single
  have he5 := (mem_fiveDonors G e).1 (hall.symm ▸ he)
  obtain ⟨y,k,l,Q⟩ := five_donor_pattern G hc (cross e he) (kite e he) he5.2
  have hxm := (mem_metTerminals G e x).2 ⟨hx,L.second,L.e₂,heb⟩
  have Q' := five_pattern_at_single G Q hxm (fun h => hea (h _ L.e₁))
  obtain ⟨hi,hj⟩ := opposite_five_avoids_pair G hc P Q'
    (cross d hd) (kite d hd) (cross e he) (kite e he) L hda heb
  refine ⟨e,k,l,he,heb,Q',?_,?_,?_,?_⟩
  · intro h
    exact hi (h.symm ▸ Q'.met_i)
  · intro h
    exact hi (h.symm ▸ Q'.met_j)
  · intro h
    exact hj (h.symm ▸ Q'.met_i)
  · intro h
    exact hj (h.symm ▸ Q'.met_j)

end Main7A2
