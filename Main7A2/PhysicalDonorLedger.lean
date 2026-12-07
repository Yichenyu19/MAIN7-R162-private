import Main7A2.AllParentHits

open Main7 Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

noncomputable def twoSet : Finset V := by
  classical
  exact univ.filter (fun x => G.degree x = 2)

noncomputable def parentSet : Finset V := by
  classical
  exact univ.filter (fun p => ∃ x, G.degree x = 2 ∧ G.Adj x p)

noncomputable def donorSet : Finset V := by
  classical
  exact univ.filter (fun d => d ∉ twoSet G ∧ d ∉ parentSet G ∧
    ∃ p ∈ parentSet G, G.Adj d p)

@[simp] theorem mem_twoSet (x : V) : x ∈ twoSet G ↔ G.degree x = 2 := by
  classical
  simp [twoSet]

@[simp] theorem mem_parentSet (p : V) :
    p ∈ parentSet G ↔ ∃ x, G.degree x = 2 ∧ G.Adj x p := by
  classical
  simp [parentSet]

@[simp] theorem mem_donorSet (d : V) :
    d ∈ donorSet G ↔ d ∉ twoSet G ∧ d ∉ parentSet G ∧
      ∃ p ∈ parentSet G, G.Adj d p := by
  classical
  simp only [donorSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem neighboursIn_filter_card (S : Finset V) (v : V) :
    Main7.neighboursIn G S v = ((S.filter (G.Adj v)).card : ℤ) := by
  unfold Main7.neighboursIn
  rw [← Finset.sum_filter]
  simp

theorem parent_degree (hc : SevenCritical G) {p : V} (hp : p ∈ parentSet G) :
    G.degree p = 7 := by
  obtain ⟨x,hx,hxp⟩ := (mem_parentSet G p).1 hp
  exact degree_two_parent_full hc hx hxp.symm

theorem terminal_has_two_parents {x : V} (hx : x ∈ twoSet G) :
    Main7.neighboursIn G (parentSet G) x = 2 := by
  classical
  have h : (parentSet G).filter (G.Adj x) = G.neighborFinset x := by
    ext p
    rw [Finset.mem_filter, G.mem_neighborFinset, mem_parentSet]
    exact ⟨fun h => h.2, fun e => ⟨⟨x,(mem_twoSet G x).1 hx,e⟩,e⟩⟩
  rw [neighboursIn_filter_card, h, SimpleGraph.card_neighborFinset_eq_degree,
    (mem_twoSet G x).1 hx]
  norm_num

theorem parent_has_one_terminal (hc : SevenCritical G) {p : V}
    (hp : p ∈ parentSet G) : Main7.neighboursIn G (twoSet G) p = 1 := by
  classical
  obtain ⟨x,hx,hxp⟩ := (mem_parentSet G p).1 hp
  have he : (twoSet G).filter (G.Adj p) = {x} := by
    ext z
    rw [Finset.mem_filter, mem_twoSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hz,hpz⟩
      exact degree_two_unique_parent_terminal hc hz hx hpz hxp.symm
    · intro e
      subst z
      exact ⟨hx,hxp.symm⟩
  rw [neighboursIn_filter_card, he]
  simp

/-- Disjoint parent pairs, counted on physical vertices rather than a chosen
ordering of their legs. -/
theorem parentSet_card (hc : SevenCritical G) :
    (parentSet G).card = 2 * (twoSet G).card := by
  classical
  have hT : Main7.edgesBetween G (twoSet G) (parentSet G) =
      2 * ((twoSet G).card : ℤ) := by
    unfold Main7.edgesBetween
    calc
      _ = ∑ x ∈ twoSet G, (2 : ℤ) :=
        Finset.sum_congr rfl (fun x hx => terminal_has_two_parents G hx)
      _ = _ := by simp [mul_comm]
  have hP : Main7.edgesBetween G (parentSet G) (twoSet G) =
      ((parentSet G).card : ℤ) := by
    unfold Main7.edgesBetween
    calc
      _ = ∑ p ∈ parentSet G, (1 : ℤ) :=
        Finset.sum_congr rfl (fun p hp => parent_has_one_terminal G hc hp)
      _ = _ := by simp
  rw [Main7.edgesBetween_comm] at hT
  omega

/-- Once adjacent parent pairs have been excluded, each parent has exactly
six actual neighbours in the donor set. Independence of the parent set is
an explicit upstream hypothesis. -/
theorem parent_has_six_donors (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {p : V} (hp : p ∈ parentSet G) :
    Main7.neighboursIn G (donorSet G) p = 6 := by
  classical
  obtain ⟨x,hx,hxp⟩ := (mem_parentSet G p).1 hp
  have he : (donorSet G).filter (G.Adj p) = (G.neighborFinset p).erase x := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨hw,hpw⟩
      have hnot := ((mem_donorSet G w).1 hw).1
      exact ⟨fun e => hnot ((mem_twoSet G w).2 (e.symm ▸ hx)),hpw⟩
    · rintro ⟨hne,hpw⟩
      refine ⟨(mem_donorSet G w).2 ⟨?_,?_,p,hp,hpw.symm⟩,hpw⟩
      · intro hw
        exact hne (degree_two_unique_parent_terminal hc
          ((mem_twoSet G w).1 hw) hx hpw hxp.symm)
      · intro hw
        exact independent p hp w hw hpw
  rw [neighboursIn_filter_card, he,
    Finset.card_erase_of_mem ((G.mem_neighborFinset p x).mpr hxp.symm),
    SimpleGraph.card_neighborFinset_eq_degree, parent_degree G hc hp]
  norm_num

theorem donorSet_card_ge_six (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).Nonempty) : 6 ≤ (donorSet G).card := by
  classical
  obtain ⟨x,hx⟩ := hT
  have hn : 0 < (G.neighborFinset x).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, (mem_twoSet G x).1 hx]
    decide
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hn
  have hp' : p ∈ parentSet G := (mem_parentSet G p).2
    ⟨x,(mem_twoSet G x).1 hx,(G.mem_neighborFinset x p).1 hp⟩
  have h6 := parent_has_six_donors G hc independent hp'
  rw [neighboursIn_filter_card] at h6
  have hle := Finset.card_le_card (Finset.filter_subset (G.Adj p) (donorSet G))
  omega

theorem allParentHits_eq_filter (d : V) :
    allParentHits G d = (parentSet G).filter (G.Adj d) := by
  classical
  ext p
  simp only [allParentHits, Finset.mem_filter, SimpleGraph.mem_neighborFinset, mem_parentSet]
  exact and_comm

/-- The full A2 donor ledger now connects the physical 7-critical graph
to the numerical window. The external local colouring rules, independent
parents and the CLMZ charge bound remain explicit inputs. -/
theorem physical_donor_window (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).Nonempty)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2) :
    let t := (twoSet G).card
    let nD := (donorSet G).card
    let q := ((donorSet G).filter (fun v => Main7.neighboursIn G (parentSet G) v = 5)).card
    2 ≤ t ∧ t ≤ 5 ∧ 4*t ≤ q + 8 ∧ nD - q ≤ 10 - 2*t ∧
      (t = 5 → nD = 12 ∧ q = 12) := by
  classical
  dsimp
  have hcap (d : V) (hd : d ∈ donorSet G) :
      Main7.neighboursIn G (parentSet G) d ≤ 5 := by
    have h := (all_parent_hits_le_five G hc (cross d hd) (kite d hd)).1
    rw [allParentHits_eq_filter] at h
    rw [neighboursIn_filter_card]
    exact_mod_cast h
  obtain ⟨h1,h2⟩ := donor_incidence_ledger G (parentSet G) (donorSet G)
    (twoSet G).card (parentSet_card G hc)
    (fun _ hp => parent_has_six_donors G hc independent hp) hcap
  have hn := donorSet_card_ge_six G hc independent hT
  have ht := Finset.card_pos.mpr hT
  have h1n : 12 * (twoSet G).card ≤ 5 * (donorSet G).card := by exact_mod_cast h1
  have h2n : 12 * (twoSet G).card ≤ 4 * (donorSet G).card +
      ((donorSet G).filter (fun v => Main7.neighboursIn G (parentSet G) v = 5)).card := by
    exact_mod_cast h2
  obtain ⟨hlo,hhi,hq,hlow⟩ := donor_count_window _ _ _ ht hn hcharge h1n h2n
  refine ⟨hlo,hhi,hq,hlow,?_⟩
  intro h5
  apply donor_count_five
  · exact Finset.card_le_card (Finset.filter_subset _ _)
  · omega
  · omega

end Main7A2
