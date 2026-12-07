import Main7A2.TwoTerminalInitial

open Main7 Finset

namespace Main7A2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- The entire t=2 branch of the fixed A2 degree-two section,
under its already established parent independence and fee bound. -/
theorem two_terminal_pair_impossible (hc : SevenCritical G)
    (independent : ∀ p ∈ parentSet G, ∀ q ∈ parentSet G, ¬ G.Adj p q)
    (hT : (twoSet G).card = 2)
    (hcharge : (donorSet G).card ≤ 2 * (twoSet G).card + 2)
    {x z : V} (hx : G.degree x = 2) (hz : G.degree z = 2) (hxz : x ≠ z)
    (L : TerminalLegs G x) (C : TerminalLegs G z) : False := by
  classical
  let a := L.first
  let b := L.second
  let c := C.first
  let d := C.second
  have hxm := (mem_twoSet G x).2 hx
  have hzm := (mem_twoSet G z).2 hz
  have hset : ({x,z} : Finset V) = twoSet G := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hxm
      · exact hzm
    · simp [hT,hxz]
  have cross {u v : V} (e : G.Adj x u) (f : G.Adj z v) : u ≠ v := by
    intro he
    subst v
    exact hxz (degree_two_unique_parent_terminal hc hx hz e.symm f.symm)
  have hab : a ≠ b := L.distinct
  have hac : a ≠ c := cross L.e₁ C.e₁
  have had : a ≠ d := cross L.e₁ C.e₂
  have hbc : b ≠ c := cross L.e₂ C.e₁
  have hbd : b ≠ d := cross L.e₂ C.e₂
  have hcd : c ≠ d := C.distinct
  have hb := (mem_parentSet G b).2 ⟨x,hx,L.e₂⟩
  have hcc := (mem_parentSet G c).2 ⟨z,hz,C.e₁⟩
  have hdd := (mem_parentSet G d).2 ⟨z,hz,C.e₂⟩
  obtain ⟨φ,p,r,s,hpa,hpb,hrc,hsd,hrs⟩ :=
    two_terminal_initial_colours G hc independent hT hcharge hx hz hxz L C
  obtain ⟨ψ,i,j,l,m,hi,hj,hl,hm,hij,hlm⟩ :=
    two_pair_missing_assignment hab hac had hbc hbd hcd
      (terminalCore_twin G hc independent hT hcharge hb hcc)
      (terminalCore_twin G hc independent hT hcharge hb hdd)
      φ hpa hpb hrc hsd hrs
  let χ (v : V) : Fin 7 := if v = a then i else if v = b then j else if v = c then l else m
  have ca : χ a = i := by simp [χ]
  have cb : χ b = j := by simp [χ,hab.symm]
  have cc : χ c = l := by simp [χ,hac.symm,hbc.symm]
  have cd : χ d = m := by simp [χ,had.symm,hbd.symm,hcd.symm]
  have terminal_cases (y : V) (hy : y ∈ twoSet G) : y = x ∨ y = z := by
    rw [← hset] at hy
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hy
  apply hc.no_seven_colour
  apply restore_all_terminal_legs G hc ψ χ
  · intro v hv
    obtain ⟨y,hy,ey⟩ := (mem_parentSet G v).1 hv
    rcases terminal_cases y ((mem_twoSet G y).2 hy) with hyx | hyz
    · subst y
      rcases L.exhaustive v ey with h | h
      · change v = a at h
        subst v
        simpa only [ca] using hi
      · change v = b at h
        subst v
        simpa only [cb] using hj
    · subst y
      rcases C.exhaustive v ey with h | h
      · change v = c at h
        subst v
        simpa only [cc] using hl
      · change v = d at h
        subst v
        simpa only [cd] using hm
  · intro y u v hy eu ev huv
    rcases terminal_cases y hy with hyx | hyz
    · subst y
      rcases L.exhaustive u eu with hu | hu <;>
        rcases L.exhaustive v ev with hv | hv
      · exact False.elim (huv (hu.trans hv.symm))
      · change u = a at hu
        change v = b at hv
        simpa only [hu,hv,ca,cb] using hij
      · change u = b at hu
        change v = a at hv
        simpa only [hu,hv,ca,cb] using hij.symm
      · exact False.elim (huv (hu.trans hv.symm))
    · subst y
      rcases C.exhaustive u eu with hu | hu <;>
        rcases C.exhaustive v ev with hv | hv
      · exact False.elim (huv (hu.trans hv.symm))
      · change u = c at hu
        change v = d at hv
        simpa only [hu,hv,cc,cd] using hlm
      · change u = d at hu
        change v = c at hv
        simpa only [hu,hv,cc,cd] using hlm.symm
      · exact False.elim (huv (hu.trans hv.symm))

theorem no_two_terminals_of_charge (hc : SevenCritical G)
    (hinter : NoInterpairEdges G) (charge : V → ℚ)
    (hpay : ParentReceipts G charge)
    (hnonneg : ∀ v, 0 ≤ charge v) (htotal : ∑ v, charge v ≤ 2) :
    (twoSet G).card ≠ 2 := by
  classical
  intro hT
  obtain ⟨x,hxm⟩ := Finset.card_pos.mp (show 0 < (twoSet G).card by omega)
  obtain ⟨z,hzm,hzx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset V).card < (twoSet G).card by simp [hT])
  have hxz : x ≠ z := by simpa [eq_comm] using hzx
  have hx := (mem_twoSet G x).1 hxm
  have hz := (mem_twoSet G z).1 hzm
  obtain ⟨a,ha⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset x).card by rw [SimpleGraph.card_neighborFinset_eq_degree,hx]; decide)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp
    (show 0 < (G.neighborFinset z).card by rw [SimpleGraph.card_neighborFinset_eq_degree,hz]; decide)
  exact two_terminal_pair_impossible G hc
    (parentSet_independent_of_charge hc hinter charge hpay hnonneg htotal)
    hT (donor_card_charge_bound hc charge hpay hnonneg htotal)
    hx hz hxz (legsOfTwo G hx ((G.mem_neighborFinset x a).1 ha))
    (legsOfTwo G hz ((G.mem_neighborFinset z b).1 hb))

end Main7A2
