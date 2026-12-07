import Main7A2.FiveTerminalShape

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The actual open neighbourhood of any parent in the terminal-deleted
graph is its donor neighbourhood; no t=2 hypothesis is needed. -/
theorem terminalCore_adj_iff_donor (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {p : V} (hp : p ∈ parentSet G) (v : V) :
    (terminalCore G).Adj p v ↔ v ∈ donorSet G ∧ G.Adj p v := by
  rw [terminalCore_adj]
  have hn : p ∉ twoSet G := fun h => terminal_not_parent G hc h hp
  simp only [hn,not_false_eq_true,true_and]
  constructor
  · rintro ⟨e,hv⟩
    exact ⟨(mem_donorSet G v).2 ⟨hv,
      fun hv' => independent p hp v hv' e,p,hp,e.symm⟩,e⟩
  · rintro ⟨hv,e⟩
    exact ⟨e,((mem_donorSet G v).1 hv).1⟩

noncomputable local instance : DecidableRel (terminalCore G).Adj := Classical.decRel _

theorem terminalCore_parent_degree_general (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {p : V} (hp : p ∈ parentSet G) :
    (terminalCore G).degree p = 6 := by
  classical
  have he : (terminalCore G).neighborFinset p = (donorSet G).filter (G.Adj p) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_filter,terminalCore_adj_iff_donor G hc independent hp]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,he]
  exact parent_donor_count G hc independent hp

/-- If every donor of one parent sees a second parent, equality of their
six physical donor neighbours gives a genuine graph twin relation. -/
theorem parent_twin_of_donor_subset (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    {a b : V} (ha : a ∈ parentSet G) (hb : b ∈ parentSet G)
    (h : ∀ f ∈ donorSet G, G.Adj a f → G.Adj b f) :
    ∀ v, (terminalCore G).Adj a v ↔ (terminalCore G).Adj b v := by
  classical
  have he : (donorSet G).filter (G.Adj a) = (donorSet G).filter (G.Adj b) := by
    apply Finset.eq_of_subset_of_card_le
    · intro f hf
      obtain ⟨hfD,haf⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_filter.mpr ⟨hfD,h f hfD haf⟩
    · rw [parent_donor_count G hc independent ha,parent_donor_count G hc independent hb]
  intro v
  rw [terminalCore_adj_iff_donor G hc independent ha,
    terminalCore_adj_iff_donor G hc independent hb,
    ← Finset.mem_filter,he,Finset.mem_filter]

/-- All four parents in either rigid pair are actual twins of the
corresponding parent of x, in the common terminal-deleted graph. -/
theorem saturated_side_twins (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (hall : fiveDonors G = donorSet G)
    {d e x i j k l : V} (hd : d ∈ donorSet G) (he : e ∈ donorSet G)
    (P : FiveDonorPattern G d x i j) (Q : FiveDonorPattern G e x k l)
    (L : TerminalLegs G x) (hda : G.Adj d L.first) (heb : G.Adj e L.second)
    (henum : twoSet G = {x,i,j,k,l})
    {p : V} (hp : G.Adj i p ∨ G.Adj j p) :
    ∀ v, (terminalCore G).Adj L.first v ↔ (terminalCore G).Adj p v := by
  have ha := (mem_parentSet G L.first).2 ⟨x,P.met_degree P.met_x,L.e₁⟩
  have hb : p ∈ parentSet G := by
    rcases hp with h | h
    · exact (mem_parentSet G p).2 ⟨i,P.met_degree P.met_i,h⟩
    · exact (mem_parentSet G p).2 ⟨j,P.met_degree P.met_j,h⟩
  apply parent_twin_of_donor_subset G hc independent ha hb
  intro f hf haf
  have h := saturated_donor_on_side G hc cross kite hall hd he P Q L hda heb henum hf haf.symm
  rcases hp with hp | hp
  · exact (h.1 _ hp).symm
  · exact (h.2 _ hp).symm

end Main7A2
