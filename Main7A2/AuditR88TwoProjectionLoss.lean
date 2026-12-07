import Main7A2.AuditR88TwoProjectionCapacity
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}
variable {φ : ProperEdgeColouring (FanRoot G s x) 7} {c : Fin 7}
variable {F : SimpleGraph V} [DecidableRel F.Adj]

/-- A five-owner presenting the removed colour loses a good
slot at every support whose edge to that owner survives. -/
theorem good_five_leg_deleted (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    {w y : V} (hw : w ∈ GoodSixSlots F s x)
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (g : (FanRoot G s x).Adj w y) (hp : ¬ φ.Missing y c) :
    φ.colour g = c := by
  classical
  let H := φ.rootedRetention (univ.erase c)
  by_contra hn
  have hg : H.Adj w y := .inl ⟨g,mem_erase.mpr ⟨hn,mem_univ _⟩⟩
  have hle := SimpleGraph.degree_le_of_le hFH (v := w)
  change F.degree w ≤ H.degree w at hle
  have hw6 := (mem_filter.mp hw).2.2.1
  have hu := hcap w
  change H.degree w ≤ 6 at hu
  have heq : F.degree w = H.degree w := by omega
  have hyF := (mem_filter.mp hw).2.2.2 y hys hyx
    (AuditTight.star_of_degree_eq hFH heq hg)
  have hyH := r85_present_retention_degree e φ c hp
  change H.degree y + 1 = G.degree y at hyH
  have hd := SimpleGraph.degree_le_of_le hFH (v := y)
  change F.degree y ≤ H.degree y at hd
  omega

/-- A six-degree cross-owner stem can be good only if both it
and its specified five-owner miss the removed colour. -/
theorem good_cross_owner_misses (e : G.Adj s x)
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hcap : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    {w y : V} (hw : w ∈ GoodSixSlots F s x) (hw6 : G.degree w = 6)
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (g : (FanRoot G s x).Adj w y) :
    φ.Missing w c ∧ φ.Missing y c := by
  have hm := good_six_misses e hFH hw hw6
  refine ⟨hm,?_⟩
  by_contra hn
  exact hm g (good_five_leg_deleted e hFH hcap hw hys hyx hy g hn)

/-- The cross-owner loss occurs on the union, and the additional
pure-support loss on the intersection. These counts are on
disjoint physical resources; they do not add losses from
different root tables. -/
theorem joint_lost_slots (hc : SevenCritical G) (e : G.Adj s x) (hs : G.degree s = 6)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {c d : Fin 7} (hcd : c ≠ d)
    {F J : SimpleGraph V} [DecidableRel F.Adj] [DecidableRel J.Adj]
    (hFH : F ≤ φ.rootedRetention (univ.erase c))
    (hJH : J ≤ φ.rootedRetention (univ.erase d))
    (hcapc : ∀ v, (φ.rootedRetention (univ.erase c)).degree v ≤ 6)
    (hcapd : ∀ v, (φ.rootedRetention (univ.erase d)).degree v ≤ 6)
    (hgoodF : 3 ≤ (GoodSixSlots F s x).card)
    (hgoodJ : 3 ≤ (GoodSixSlots J s x).card)
    (K L : Finset V)
    (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (hKdead : Disjoint K (GoodSixSlots F s x ∪ GoodSixSlots J s x))
    (hL : L ⊆ Pure G s x)
    (hLdead : Disjoint L (GoodSixSlots F s x ∩ GoodSixSlots J s x)) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card + K.card + L.card ≤
      (Pure G s x).card := by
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
  have hBCK : Disjoint (B ∪ C) K := by
    apply disjoint_left.mpr
    intro v hv hw
    have h6 := hK6 v hw
    rcases mem_union.mp hv with h | h
    · have h7 := (mem_filter.mp h).2.1
      omega
    · have h5 := (mem_filter.mp h).2
      omega
  have hsubBC : B ∪ C ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have hsubBCK : (B ∪ C) ∪ K ⊆ A := union_subset hsubBC hK
  have hU : U ⊆ A \ ((B ∪ C) ∪ K) := by
    intro v hv
    have aux {T : SimpleGraph V} [DecidableRel T.Adj] {r : Fin 7}
        (hTH : T ≤ φ.rootedRetention (univ.erase r))
        (hcap : ∀ v, (φ.rootedRetention (univ.erase r)).degree v ≤ 6)
        (hvT : v ∈ GoodSixSlots T s x) : v ∈ A \ ((B ∪ C) ∪ K) := by
      have hvG := good_stem e hTH hvT
      have hleg := good_low_legs_le_one e hTH hcap hvT
      refine mem_sdiff.mpr ⟨hvG.1,?_⟩
      intro h
      rcases mem_union.mp h with h | h
      · rcases mem_union.mp h with h | h
        · have h2 := (mem_filter.mp h).2.2
          omega
        · have h5 := (mem_filter.mp h).2
          have h6 := hvG.2
          omega
      · exact disjoint_left.mp hKdead h hv
    rcases mem_union.mp hv with hvF | hvJ
    · exact aux hFH hcapc hvF
    · exact aux hJH hcapd hvJ
  have hI : I ⊆ P \ L := by
    intro v hv
    exact mem_sdiff.mpr ⟨double_good_pure hc e hcd hFH hJH hcapc hcapd
      (mem_inter.mp hv).1 (mem_inter.mp hv).2,fun h => disjoint_left.mp hLdead h hv⟩
  have hcu := card_le_card hU
  have hci := card_le_card hI
  have ha : A.card = 5 := stems_card e hs
  rw [card_sdiff_of_subset hsubBCK,card_union_of_disjoint hBCK,card_union_of_disjoint hBC,ha] at hcu
  rw [card_sdiff_of_subset hL] at hci
  have hbc := card_le_card hsubBCK
  rw [card_union_of_disjoint hBCK,card_union_of_disjoint hBC,ha] at hbc
  have hl := card_le_card hL
  change L.card ≤ P.card at hl
  change I.card ≤ P.card - L.card at hci
  have hcount := card_union_add_card_inter (GoodSixSlots F s x) (GoodSixSlots J s x)
  change U.card + I.card = _ at hcount
  change 1 + B.card + C.card + K.card + L.card ≤ P.card
  omega

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.good_five_leg_deleted
#print axioms Main7A2.AuditSpecial.TwoProjection.good_cross_owner_misses
#print axioms Main7A2.AuditSpecial.TwoProjection.joint_lost_slots
