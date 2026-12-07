import Main7A2.AuditR88TwoProjectionPhysical
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}

theorem stems_card (e : G.Adj s x) (hs : G.degree s = 6) :
    (Stems G s x).card = 5 := by
  unfold Stems
  rw [card_erase_of_mem ((G.mem_neighborFinset s x).2 e),SimpleGraph.card_neighborFinset_eq_degree,hs]

/-- Count the two genuine good sets. Equality forces every
pure full stem into their intersection, not just an abstract slot. -/
theorem count_two_kernels (hc : SevenCritical G) (e : G.Adj s x) (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {c d : Fin 7} (hcd : c ≠ d)
    {F J : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel J.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hJH : J ≤ φ.rootedRetention (univ.erase d))
    (hcapc : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    (hcapd : ∀ v, (φ.rootedRetention (univ.erase d)).degree v ≤ 6)
    (hgoodF : 3 ≤ (GoodSixSlots F s x).card)
    (hgoodJ : 3 ≤ (GoodSixSlots J s x).card) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card ≤ (Pure G s x).card ∧
    ((Pure G s x).card = 1 + (DoubleLow G s x).card + (NonSix G s x).card →
      Pure G s x = GoodSixSlots F s x ∩ GoodSixSlots J s x) := by
  classical
  let A := Stems G s x
  let B := DoubleLow G s x
  let C := NonSix G s x
  let P := Pure G s x
  let U := GoodSixSlots F s x ∪ GoodSixSlots J s x
  let I := GoodSixSlots F s x ∩ GoodSixSlots J s x
  have hBC : Disjoint B C := by
    apply disjoint_left.mpr
    intro v hv hw
    have h7 := (mem_filter.mp hv).2.1
    have h5 := (mem_filter.mp hw).2
    omega
  have hsubBC : B ∪ C ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hU : U ⊆ A \ (B ∪ C) := by
    intro v hv
    have aux {K : SimpleGraph V} [DecidableRel K.Adj] {r : Fin 7}
        (hKH : K ≤ φ.rootedRetention (univ.erase r))
        (hcap : ∀ v, (φ.rootedRetention (univ.erase r)).degree v ≤ 6)
        (hvK : v ∈ GoodSixSlots K s x) : v ∈ A \ (B ∪ C) := by
      have hvG := good_stem e hKH hvK
      have hleg := good_low_legs_le_one e hKH hcap hvK
      refine mem_sdiff.mpr ⟨hvG.1,?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · have h2 := (mem_filter.mp h).2.2
        omega
      · have h5 := (mem_filter.mp h).2
        have h6 := hvG.2
        omega
    rcases mem_union.mp hv with hvF | hvJ
    · exact aux hFH hcapc hvF
    · exact aux hJH hcapd hvJ
  have hI : I ⊆ P := fun v hv =>
    double_good_pure hc e hcd hFH hJH hcapc hcapd (mem_inter.mp hv).1 (mem_inter.mp hv).2
  have hcu := card_le_card hU
  have hci := card_le_card hI
  have ha : A.card = 5 := stems_card e hs
  rw [card_sdiff_of_subset hsubBC,card_union_of_disjoint hBC,ha] at hcu
  have hbc := card_le_card hsubBC
  rw [card_union_of_disjoint hBC,ha] at hbc
  have hcount := card_union_add_card_inter (GoodSixSlots F s x) (GoodSixSlots J s x)
  change U.card + I.card = _ at hcount
  change 1 + B.card + C.card ≤ P.card ∧
    (P.card = 1 + B.card + C.card → P = I)
  refine ⟨by omega,?_⟩
  intro he
  exact (eq_of_subset_of_card_le hI (by omega)).symm

/-- For every genuine root table and every pair of distinct
common colours, actual kernels witness the sharp inequality. -/
theorem actual_pair (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {c d : Fin 7}
    (hc' : c ∈ commonPresent φ) (hd' : d ∈ commonPresent φ) (hcd : c ≠ d) :
    ∃ F ≤ φ.rootedRetention (univ.erase c),
      ∃ J ≤ φ.rootedRetention (univ.erase d),
      EdgeMinimalObstruction F 6 ∧ EdgeMinimalObstruction J 6 ∧
      F.Adj s x ∧ J.Adj s x ∧
      3 ≤ (GoodSixSlots F s x).card ∧ 3 ≤ (GoodSixSlots J s x).card ∧
      1 + (DoubleLow G s x).card + (NonSix G s x).card ≤ (Pure G s x).card ∧
      ((Pure G s x).card = 1 + (DoubleLow G s x).card + (NonSix G s x).card →
        Pure G s x = GoodSixSlots F s x ∩ GoodSixSlots J s x) := by
  classical
  obtain ⟨F,hFH,hF,hrootF,hcapF,hgoodF⟩ :=
    r85_single_good_kernel hc nearGoodSix_proved e hs hx φ c hc'
  obtain ⟨J,hJH,hJ,hrootJ,hcapJ,hgoodJ⟩ :=
    r85_single_good_kernel hc nearGoodSix_proved e hs hx φ d hd'
  obtain ⟨hcount,heq⟩ := count_two_kernels hc e hs φ hcd hFH hJH hcapF hcapJ hgoodF hgoodJ
  exact ⟨F,hFH,J,hJH,hF,hJ,hrootF,hrootJ,hgoodF,hgoodJ,hcount,heq⟩

/-- R66 Lemma two-projection-capacity at D=7, with no external
near-good lemma hypothesis. -/
theorem capacity (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card ≤ (Pure G s x).card := by
  classical
  obtain ⟨φ⟩ := hc.edge_deletion_seven_colour e
  have hcard := commonPresent_card hc e φ
  have htwo : (commonPresent φ).card = 2 := by omega
  obtain ⟨c,d,hcd,he⟩ := card_eq_two.mp htwo
  have hcm : c ∈ commonPresent φ := by rw [he]; simp
  have hdm : d ∈ commonPresent φ := by rw [he]; simp
  obtain ⟨F,hFH,J,hJH,hF,hJ,hrootF,hrootJ,hgoodF,hgoodJ,hcount,heq⟩ :=
    actual_pair hc e hs hx φ hcm hdm hcd
  exact hcount

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.stems_card
#print axioms Main7A2.AuditSpecial.TwoProjection.count_two_kernels
#print axioms Main7A2.AuditSpecial.TwoProjection.actual_pair
#print axioms Main7A2.AuditSpecial.TwoProjection.capacity
