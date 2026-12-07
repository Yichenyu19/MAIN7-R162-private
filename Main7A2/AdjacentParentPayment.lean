import Main7A2.AdjacentPathPhysical

open Main7 Finset
open scoped BigOperators

namespace Main7A2

variable {V : Type*} {G : SimpleGraph V}

/-- All edges incident with a vertex outside the deleted triangle survive. -/
theorem triangleCore_adj_of_away {x a b v w : V}
    (e : G.Adj v w) (hx : v ≠ x) (ha : v ≠ a) (hb : v ≠ b) :
    (triangleCore G x a b).Adj v w :=
  fanRoot_adj_of_ne (fanRoot_adj_of_ne (fanRoot_adj_of_ne e hx ha) hx hb) ha hb

def triangleCore_legs_of_away {x a b z : V}
    (L : TerminalLegs G z) (hx : z ≠ x) (ha : z ≠ a) (hb : z ≠ b) :
    TerminalLegs (triangleCore G x a b) z where
  first := L.first
  second := L.second
  e₁ := triangleCore_adj_of_away L.e₁ hx ha hb
  e₂ := triangleCore_adj_of_away L.e₂ hx ha hb
  distinct := L.distinct
  exhaustive w e := L.exhaustive w
    (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp (fanRoot_adj_iff.mp e).1).1).1

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A donor of an adjacent pair cannot meet any parent of another
degree-two terminal. This has no discharging assumptions. -/
theorem adjacent_pair_no_other_terminal {x z d : V}
    (hc : SevenCritical G) (hx : G.degree x = 2)
    (L : TerminalLegs G x) (hab : G.Adj L.first L.second)
    (hz : G.degree z = 2) (C : TerminalLegs G z) (hzx : z ≠ x)
    (hdx : d ≠ x) (hda : d ≠ L.first) (hdb : d ≠ L.second) (hdz : d ≠ z)
    (had : G.Adj L.first d) (hdc : G.Adj d C.first) : False := by
  have ha7 := degree_two_parent_full hc hx L.e₁.symm
  have hb7 := degree_two_parent_full hc hx L.e₂.symm
  have haz : L.first ≠ z := by
    intro he
    rw [he,hz] at ha7
    omega
  have hbz : L.second ≠ z := by
    intro he
    rw [he,hz] at hb7
    omega
  have hca : C.first ≠ L.first := by
    intro he
    have h : G.Adj L.first z := by simpa only [he] using C.e₁.symm
    exact hzx (degree_two_unique_parent_terminal hc hz hx h L.e₁.symm)
  let Z := triangleCore_legs_of_away C hzx haz.symm hbz.symm
  have e₁ : (triangleCore G x L.first L.second).Adj L.first d :=
    (triangleCore_adj_of_away had.symm hdx hda hdb).symm
  have e₂ : (triangleCore G x L.first L.second).Adj d Z.first :=
    triangleCore_adj_of_away hdc hdx hda hdb
  obtain ⟨φ,hf⟩ := triangle_initial_pair hc hx L hab
  exact triangle_no_three_edge_path hc.no_seven_colour (by decide)
    (fun ψ c => triangle_terminal_missing L rfl rfl ψ c)
    L.distinct haz hbz Z e₁ e₂ hca hdz φ hf

theorem adjacent_pair_donor_hits_le_two {x d : V}
    (hc : SevenCritical G) (hx : G.degree x = 2)
    (L : TerminalLegs G x) (hab : G.Adj L.first L.second)
    (hd : d ∈ donorSet G) (had : G.Adj L.first d) :
    (allParentHits G d).card ≤ 2 := by
  classical
  have hD := (mem_donorSet G d).1 hd
  have hdx : d ≠ x := fun h => hD.1 ((mem_twoSet G d).2 (h.symm ▸ hx))
  have hda : d ≠ L.first := by
    intro he
    exact hD.2.1 ((mem_parentSet G d).2 ⟨x,hx,by simpa only [he] using L.e₁⟩)
  have hdb : d ≠ L.second := by
    intro he
    exact hD.2.1 ((mem_parentSet G d).2 ⟨x,hx,by simpa only [he] using L.e₂⟩)
  have hsub : allParentHits G d ⊆ {L.first,L.second} := by
    intro w hw
    rw [allParentHits_eq_filter] at hw
    obtain ⟨hp,hdw⟩ := Finset.mem_filter.mp hw
    obtain ⟨z,hz,hzw⟩ := (mem_parentSet G w).1 hp
    by_cases hzx : z = x
    · subst z
      simpa only [Finset.mem_insert,Finset.mem_singleton] using L.exhaustive w hzw
    · have hdz : d ≠ z := fun h => hD.1 ((mem_twoSet G d).2 (h.symm ▸ hz))
      let C := legsOfTwo G hz hzw
      exact False.elim (adjacent_pair_no_other_terminal hc hx L hab hz C hzx
        hdx hda hdb hdz had hdw)
  have hb := Finset.card_le_card hsub
  simpa [L.distinct] using hb

/-- Exact assumption supplied by the external tight-edge path rule. -/
def NoInterpairEdges (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {x z a b : V}, G.degree x = 2 → G.degree z = 2 → x ≠ z →
    G.Adj x a → G.Adj z b → ¬ G.Adj a b

/-- Every parent of an adjacent pair has exactly five donor neighbours.
No interpair edges is retained as an explicit external premise. -/
theorem adjacent_parent_five_donors {x : V}
    (hc : SevenCritical G) (hinter : NoInterpairEdges G)
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (hab : G.Adj L.first L.second) :
    ((donorSet G).filter (G.Adj L.first)).card = 5 := by
  classical
  let a := L.first
  let b := L.second
  have hpa : a ∈ parentSet G := (mem_parentSet G a).2 ⟨x,hx,L.e₁⟩
  have hpb : b ∈ parentSet G := (mem_parentSet G b).2 ⟨x,hx,L.e₂⟩
  have hxa : x ∈ G.neighborFinset a := (G.mem_neighborFinset a x).2 L.e₁.symm
  have hba : b ∈ (G.neighborFinset a).erase x :=
    Finset.mem_erase.mpr ⟨L.e₂.ne.symm,(G.mem_neighborFinset a b).2 hab⟩
  have he : (donorSet G).filter (G.Adj a) =
      ((G.neighborFinset a).erase x).erase b := by
    ext w
    rw [Finset.mem_filter,Finset.mem_erase,Finset.mem_erase,G.mem_neighborFinset]
    constructor
    · rintro ⟨hw,haw⟩
      have h := (mem_donorSet G w).1 hw
      exact ⟨fun e => h.2.1 (e.symm ▸ hpb),
        fun e => h.1 ((mem_twoSet G w).2 (e.symm ▸ hx)),haw⟩
    · rintro ⟨hwb,hwx,haw⟩
      refine ⟨(mem_donorSet G w).2 ⟨?_,?_,a,hpa,haw.symm⟩,haw⟩
      · intro hw
        exact hwx (degree_two_unique_parent_terminal hc ((mem_twoSet G w).1 hw)
          hx haw L.e₁.symm)
      · intro hw
        obtain ⟨z,hz,hzw⟩ := (mem_parentSet G w).1 hw
        by_cases he : z = x
        · subst z
          rcases L.exhaustive w hzw with he | he
          · exact haw.ne he.symm
          · exact hwb he
        · exact hinter hx hz (Ne.symm he) L.e₁ hzw haw
  change ((donorSet G).filter (G.Adj a)).card = 5
  rw [he,Finset.card_erase_of_mem hba,Finset.card_erase_of_mem hxa,
    SimpleGraph.card_neighborFinset_eq_degree,parent_degree G hc hpa]

/-- A rational-charge contract matching the A2 degree-two subsection.
The donor receipt formula is exact equal splitting to its parent
neighbours, and the baseline is 1-2 = -1. -/
def ParentReceipts (G : SimpleGraph V) [DecidableRel G.Adj]
    (charge : V → ℚ) : Prop :=
  ∀ a ∈ parentSet G, -1 + ∑ d ∈ (donorSet G).filter (G.Adj a),
    (1 / ((allParentHits G d).card : ℚ)) ≤ charge a

theorem adjacent_parent_charge_ge {x : V}
    (hc : SevenCritical G) (hinter : NoInterpairEdges G)
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (hab : G.Adj L.first L.second) (charge : V → ℚ)
    (hpay : ParentReceipts G charge) :
    (3 : ℚ)/2 ≤ charge L.first := by
  classical
  have hpa : L.first ∈ parentSet G := (mem_parentSet G _).2 ⟨x,hx,L.e₁⟩
  have h5 := adjacent_parent_five_donors hc hinter hx L hab
  have hsum : (5 : ℚ)/2 ≤ ∑ d ∈ (donorSet G).filter (G.Adj L.first),
      1 / ((allParentHits G d).card : ℚ) := by
    calc
      (5 : ℚ)/2 = ∑ d ∈ (donorSet G).filter (G.Adj L.first), (1/2 : ℚ) := by
        simp [h5]
        <;> norm_num
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hD,had⟩ := Finset.mem_filter.mp hd
        have hle := adjacent_pair_donor_hits_le_two hc hx L hab hD had
        have hm : L.first ∈ allParentHits G d := by
          rw [allParentHits_eq_filter]
          exact Finset.mem_filter.mpr ⟨hpa,had.symm⟩
        have hp := Finset.card_pos.mpr (show (allParentHits G d).Nonempty from ⟨_,hm⟩)
        have hc' : (allParentHits G d).card = 1 ∨ (allParentHits G d).card = 2 := by omega
        rcases hc' with he | he <;> norm_num [he]
  have ha := hpay _ hpa
  linarith

/-- The adjacent-parent branch is excluded under the exact CLMZ
nonnegative charge, total charge and receipt contracts. -/
theorem adjacent_parent_pair_impossible {x : V}
    (hc : SevenCritical G) (hinter : NoInterpairEdges G)
    (hx : G.degree x = 2) (L : TerminalLegs G x)
    (hab : G.Adj L.first L.second)
    (charge : V → ℚ) (hpay : ParentReceipts G charge)
    (hnonneg : ∀ v, 0 ≤ charge v) (htotal : ∑ v, charge v ≤ 2) : False := by
  classical
  have ha := adjacent_parent_charge_ge hc hinter hx L hab charge hpay
  have hb : (3 : ℚ)/2 ≤ charge L.second :=
    adjacent_parent_charge_ge hc hinter hx L.flip hab.symm charge hpay
  have hs : (∑ v ∈ ({L.first,L.second} : Finset V), charge v) ≤ ∑ v, charge v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun v _ _ => hnonneg v)
  simp [L.distinct] at hs
  linarith

end Main7A2
