import Main7A2.Lean2EqualityPhysicalLight
import Main7A2.Lean1R1PhysicalConservation

open Main7 Finset
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000

namespace Main7A2.Lean2Equality.Physical
open Main7A2.Lean1R1Physical (owners receipt clean)
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem owner_mem {q z : V} :
    z∈owners G q ↔ G.Adj q z ∧ (G.degree z=3 ∨ G.degree z=4) := by
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact ⟨(mem_filter.mp h).2,Or.inl ((mem_filter.mp (mem_filter.mp h).1).2)⟩
    · exact ⟨(mem_filter.mp h).2,Or.inr ((mem_filter.mp (mem_filter.mp h).1).2)⟩
  · rintro ⟨e,h|h⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,e⟩)

/-- Exactly the local quartic hypotheses of the existing saturation
proof. These are explicit interfaces, not new axioms. -/
structure QuarticReceiptLocal (G : SimpleGraph V) [DecidableRel G.Adj] : Prop where
  full_two : ∀ a, G.degree a=4 → 2≤(fullRow G a).card
  owner_cap : ∀ a, G.degree a=4 → ∀ q∈fullRow G a, (owners G q).card≤3
  two_private : ∀ a, G.degree a=4 → (fullRow G a).card=2 →
    ∀ q∈fullRow G a, (owners G q).card=1
  crowd_private : ∀ a, G.degree a=4 → ∀ q∈fullRow G a,
    (owners G q).card=3 →
    ∀ p∈fullRow G a, p≠q → (owners G p).card=1

/-- Exact nine-sixths receipt implies three shared physical supports. -/
theorem quartic_shape_from_equal_receipt (hlocal : QuarticReceiptLocal G)
    (h4 : ∀ a∈layer G 4, receipt G a=9) : QuarticAllShared G := by
  intro a ha
  let F := fullRow G a
  have hpos (q : V) (hq : q∈F) : 1≤(owners G q).card := by
    have e := (G.mem_neighborFinset a q).1 (mem_filter.mp hq).1
    exact card_pos.mpr ⟨a,owner_mem.mpr ⟨e.symm,Or.inr ha⟩⟩
  have hr := h4 a ((mem_layer G a 4).2 ha)
  obtain ⟨hf,hrow⟩ := Main7A2.Collab.R1Equality.quartic_receipt_eq_shape F
    (fun q => (owners G q).card) (hlocal.full_two a ha) hpos
    (hlocal.owner_cap a ha) (hlocal.two_private a ha)
    (hlocal.crowd_private a ha) hr
  refine ⟨hf,?_⟩
  intro q hq
  have hcard := hrow q hq
  obtain ⟨z,hz,hzn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset V).card < (owners G q).card by simp [hcard])
  obtain ⟨ez,hz34⟩ := owner_mem.mp hz
  exact ⟨z,ez,by omega,fun he => hzn (by simp [he])⟩

theorem zero_clean_cover (hmin : ∀ v, 3≤G.degree v)
    (hC : (clean G).card=0) {q : V} (hq : G.degree q=6) :
    ∃ a, G.Adj q a ∧ (G.degree a=3 ∨ G.degree a=4) := by
  have hq' : q∈Main7A2.Lean1R1Physical.layer G 6 := mem_filter.mpr ⟨mem_univ _,hq⟩
  have hn : q∉clean G := by rw [card_eq_zero.mp hC]; simp
  have hp : 0<(owners G q).card := by
    by_contra hn'
    have hz : (owners G q).card=0 := by omega
    exact hn ((Main7A2.Lean1R1Physical.clean_iff_zero_owners G hmin hq').2 hz)
  obtain ⟨a,ha⟩ := card_pos.mp hp
  exact ⟨a,owner_mem.mp ha⟩

/-- Full equality-domain composition on the actual graph. The R1
conservation is directly imported from lean1, not a new premise.
The remaining explicit local interfaces are discharged by the
A2 adapter (quartic saturation, 4--5/4--4 privacy, cubic shave). -/
theorem four_low_receipt_terminal (hc : SixCritical G)
    (hE : EdgeMinimalObstruction G 6)
    (h45 : FourFivePrivacy G) (hpair : PairPrivacy G)
    (htri : SharedCubicNoTriangle G)
    (hlocal : QuarticReceiptLocal G)
    (hmin : ∀ v, 3≤G.degree v)
    (hloose : ∀ a, G.degree a=3 → (fullRow G a).card=3)
    (h3 : 0<(layer G 3).card)
    (hlow : (layer G 3).card+(layer G 4).card=4)
    (hfull : (layer G 6).card≤2*(layer G 3).card+(layer G 4).card+2)
    (hr3 : ∀ a∈layer G 3, 15≤receipt G a)
    (hr4 : ∀ a∈layer G 4, 9≤receipt G a)
    (hpure : (clean G).card=0 → (layer G 3).card=4 → (layer G 4).card=0 → False) :
    False := by
  have hbudget := Main7A2.Lean1R1Physical.clean_adjusted_conservation G hmin
  obtain ⟨hq,hC,_,h4⟩ := Main7A2.Collab.R1Equality.four_low_budget_eq
    (layer G 3) (layer G 4) (layer G 6) (receipt G) (clean G).card
    hlow hfull hr3 hr4 hbudget
  exact four_low_shape_terminal hc hE h45 hpair htri hloose
    (fun _ hq => zero_clean_cover hmin hC hq)
    (quartic_shape_from_equal_receipt hlocal h4) h3 hlow hq (hpure hC)

end Main7A2.Lean2Equality.Physical
#print axioms Main7A2.Lean2Equality.Physical.quartic_shape_from_equal_receipt
#print axioms Main7A2.Lean2Equality.Physical.zero_clean_cover
#print axioms Main7A2.Lean2Equality.Physical.four_low_receipt_terminal
