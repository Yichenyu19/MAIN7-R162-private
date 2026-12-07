import Main7A2.FiveTerminalRestoration

open Main7 Finset
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- Complete exclusion of the saturated five-terminal configuration. -/
theorem saturated_five_terminals_impossible (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite)
    (ht : (twoSet G).card = 5) (hn : (donorSet G).card = 12)
    (hall : fiveDonors G = donorSet G) : False := by
  classical
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < (donorSet G).card by omega)
  have hd5 := ((mem_fiveDonors G d).1 (hall.symm ▸ hd)).2
  obtain ⟨x,i,j,P⟩ := five_donor_pattern G hc (cross d hd) (kite d hd) hd5
  have hx := P.met_degree P.met_x
  obtain ⟨a,ha,hda⟩ := ((mem_metTerminals G d x).1 P.met_x).2
  let L := legsOfTwo G hx ha
  obtain ⟨e,k,l,he,heb,Q,hik,hil,hjk,hjl⟩ :=
    five_opposite_patterns G hc independent cross kite hall hd P L hda
  have henum := five_terminal_enumeration G P Q hik hil hjk hjl ht
  exact five_terminal_patterns_impossible G hc independent cross kite hall
    hd he P Q L hda heb hik hil hjk hjl henum

/-- A2, Section "Excluding vertices of degree two", as a single
physical theorem. The external CLMZ path/colouring and charge
contracts are deliberately explicit hypotheses. -/
theorem no_degree_two_of_charge (hc : SevenCritical G)
    (hinter : NoInterpairEdges G) (charge : V → ℚ)
    (hpay : ParentReceipts G charge)
    (hnonneg : ∀ v, 0 ≤ charge v) (htotal : ∑ v, charge v ≤ 2)
    (cross : ∀ d ∈ donorSet G, (metPairs G d).RootCross)
    (kite : ∀ d ∈ donorSet G, (metPairs G d).RootKite) :
    ∀ x, G.degree x ≠ 2 := by
  classical
  intro x hx
  have hT : (twoSet G).Nonempty := ⟨x,(mem_twoSet G x).2 hx⟩
  have independent := parentSet_independent_of_charge hc hinter charge hpay hnonneg htotal
  have hcharge := donor_card_charge_bound hc charge hpay hnonneg htotal
  have hwindow := physical_donor_window G hc independent hT cross kite hcharge
  dsimp at hwindow
  have hne := no_two_terminals_of_charge G hc hinter charge hpay hnonneg htotal
  have ht : 3 ≤ (twoSet G).card := by omega
  obtain ⟨ht5,hn,hall⟩ :=
    two_terminal_count_eq_five_of_ge_three G hc independent cross kite hcharge ht
  exact saturated_five_terminals_impossible G hc independent cross kite ht5 hn hall

end Main7A2
