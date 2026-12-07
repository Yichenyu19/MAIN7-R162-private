import Main7A2.R39CQuarticSaturatedAllPrivate
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2
open AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable [DecidableRel G.Adj]

/-- A zero-charge all-full quartic cannot have just one private
support and three saturated supports. -/
theorem r39c_quartic_full_signature_impossible (hc : SevenCritical G)
    {v : V} (hv : G.degree v = 4)
    (hf : (fullNeighbours G v).card = 4)
    (hp : (PrivateFourSlots G v).card = 1)
    (hh : (HalfFourSlots G v).card = 0) : False := by
  classical
  obtain ⟨w,hw,hwn⟩ := exists_mem_notMem_of_card_lt_card
    (show (PrivateFourSlots G v).card < (fullNeighbours G v).card by omega)
  have hlow := four_full_low_card hc hv hw
  have hn1 : (lowHits G w).card ≠ 1 := fun h => hwn (mem_filter.mpr ⟨hw,h⟩)
  have hn2 : (lowHits G w).card ≠ 2 := by
    intro h
    have hmem : w ∈ HalfFourSlots G v := mem_filter.mpr ⟨hw,h⟩
    have hpos := card_pos.mpr (show (HalfFourSlots G v).Nonempty from ⟨w,hmem⟩)
    omega
  have hsat : 3 ≤ (lowHits G w).card := by omega
  have hs : (fullNeighbours G v).erase w ⊆ PrivateFourSlots G v := by
    intro u hu
    obtain ⟨huw,huF⟩ := mem_erase.mp hu
    have hpriv := r39c_four_saturated_all_other_private hc hv hw hsat u huF huw
    exact mem_filter.mpr ⟨huF,by rw [hpriv,card_singleton]⟩
  have hcard := card_le_card hs
  rw [card_erase_of_mem hw,hf,hp] at hcard
  omega

/-- A three-clean counterexample necessarily has a zero-charge
quartic with exactly two full and two six neighbours. -/
theorem r39c_three_clean_requires_two_six (hc : SevenCritical G)
    (hS : defectSum G ≤ 2) (hC : (clmzC G).Nonempty)
    (hz : (ActualClean G).card = 3) :
    ∃ v, G.degree v = 4 ∧ (fullNeighbours G v).card = 2 ∧
      (PrivateFourSlots G v).card = 2 := by
  obtain ⟨v,hv,h⟩ := r38c_three_clean_private_four_signatures G hc hS hC hz
  rcases h with h | ⟨hf,hp,hh⟩
  · exact ⟨v,hv,h⟩
  · exact False.elim (r39c_quartic_full_signature_impossible G hc hv hf hp hh)

end Main7A2
#print axioms Main7A2.r39c_quartic_full_signature_impossible
#print axioms Main7A2.r39c_three_clean_requires_two_six
