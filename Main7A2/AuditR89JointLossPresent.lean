import Main7A2.AuditR89ClearCrossOwners
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}

/-- VAL bounds the entire physical six-stem set by two. -/
theorem cross_targets_le_two (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6) :
    K.card ≤ 2 := by
  classical
  let A := (G.neighborFinset s).filter (fun v => G.degree v = 7 ∧ v ≠ x)
  have ha := hc.vizing_adjacency e
  change 8 ≤ G.degree x + A.card at ha
  have hsub : A ∪ K ⊆ Stems G s x := by
    apply union_subset _ hK
    intro v hv
    exact mem_erase.mpr ⟨(mem_filter.mp hv).2.2,(mem_filter.mp hv).1⟩
  have hd : Disjoint A K := by
    apply disjoint_left.mpr
    intro v hv hw
    have h7 := (mem_filter.mp hv).2.1
    have h6 := hK6 v hw
    omega
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd,stems_card e hs] at h
  omega

/-- Physical neighbours of y whose edge has the specified
colour. This set has at most one element by properness. -/
def Removed (φ : ProperEdgeColouring (FanRoot G s x) 7) (y : V) (c : Fin 7) : Finset V :=
  univ.filter (fun w => ∃ g : (FanRoot G s x).Adj y w, φ.colour g = c)

theorem removed_le_one (φ : ProperEdgeColouring (FanRoot G s x) 7) (y : V) (c : Fin 7) :
    (Removed φ y c).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨f,hf⟩ := (mem_filter.mp hu).2
  obtain ⟨g,hg⟩ := (mem_filter.mp hv).2
  by_contra h
  exact φ.proper f g h (hf.trans hg.symm)

def CommonPure (G : SimpleGraph V) [DecidableRel G.Adj] (s x y : V) : Finset V :=
  (Pure G s x).filter (G.Adj y)

/-- All cross-owner losses, plus all common pure supports except
the actual removed edge, are charged in the same genuine table. -/
theorem joint_loss_from_cleared (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v))
    {y : V} (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {c : Fin 7}
    (hcc : c ∈ commonPresent φ) (hp : ¬ φ.Missing y c)
    (hdead : ∀ v ∈ K, ∀ a ∈ commonPresent φ, ¬ (φ.Missing v a ∧ φ.Missing (owner v) a)) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card + K.card +
      ((CommonPure G s x y) \ Removed φ y c).card ≤ (Pure G s x).card := by
  classical
  have hh := commonPresent_card hc e φ
  obtain ⟨d,hd,hdn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({c}:Finset (Fin 7)).card < (commonPresent φ).card by simp; omega)
  have hcd : c ≠ d := fun h => hdn (by simp [h])
  obtain ⟨F,hFH,hF,hrootF,hcapF,hgoodF⟩ :=
    r85_single_good_kernel hc nearGoodSix_proved e hs hx φ c hcc
  obtain ⟨J,hJH,hJ,hrootJ,hcapJ,hgoodJ⟩ :=
    r85_single_good_kernel hc nearGoodSix_proved e hs hx φ d hd
  have hKdead : Disjoint K (GoodSixSlots F s x ∪ GoodSixSlots J s x) := by
    apply disjoint_left.mpr
    intro v hv hg
    obtain ⟨hvs,hvx⟩ : v ≠ s ∧ v ≠ x := by
      obtain ⟨hvx,hvN⟩ := mem_erase.mp (hK hv)
      exact ⟨((G.mem_neighborFinset s v).1 hvN).ne.symm,hvx⟩
    obtain ⟨hos,hox,ho5,eo⟩ := ho v hv
    let g : (FanRoot G s x).Adj v (owner v) := fanRoot_adj_of_ne eo hvs hvx
    rcases mem_union.mp hg with hg | hg
    · exact hdead v hv c hcc (good_cross_owner_misses e hFH hcapF hg (hK6 v hv) hos hox ho5 g)
    · exact hdead v hv d hd (good_cross_owner_misses e hJH hcapJ hg (hK6 v hv) hos hox ho5 g)
  let L := (CommonPure G s x y) \ Removed φ y c
  have hL : L ⊆ Pure G s x := fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).1
  have hLdead : Disjoint L (GoodSixSlots F s x ∩ GoodSixSlots J s x) := by
    apply disjoint_left.mpr
    intro v hv hg
    have e' := (mem_filter.mp (mem_sdiff.mp hv).1).2
    let g : (FanRoot G s x).Adj y v := fanRoot_adj_of_ne e' hys hyx
    have hcol := good_five_leg_deleted e hFH hcapF (mem_inter.mp hg).1 hys hyx hy g.symm hp
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,g,(φ.symmetric g).trans hcol⟩)
  exact joint_lost_slots hc e hs φ hcd hFH hJH hcapF hcapJ hgoodF hgoodJ
    K L hK hK6 hKdead hL hLdead

/-- Cross-owner loss, including the possible single exceptional
common support. The initial common presence is the only
remaining colour-table premise. -/
theorem joint_loss_present (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v))
    {y : V} (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {r : Fin 7}
    (hr : r ∈ commonPresent φ) (hp : ¬ φ.Missing y r) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card + K.card +
      ((CommonPure G s x y).card - 1) ≤ (Pure G s x).card := by
  classical
  obtain ⟨ψ,hψ,hpψ,hdead⟩ := clear_cross_owners hc e hs hx K hK hK6
    (cross_targets_le_two hc e hs hx K hK hK6) owner
    (fun v hv => ⟨(ho v hv).1,(ho v hv).2.1,(ho v hv).2.2.1⟩)
    hys hyx hy φ hr hp
  have h := joint_loss_from_cleared hc e hs hx K hK hK6 owner ho hys hyx hy ψ (hψ.symm ▸ hr) hpψ hdead
  have hc1 := removed_le_one ψ y r
  have hsub : CommonPure G s x y ⊆ (CommonPure G s x y \ Removed ψ y r) ∪ Removed ψ y r := by
    intro v hv
    by_cases ht : v ∈ Removed ψ y r
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,ht⟩)
  have hcnt := card_le_card hsub
  have hcnt' := card_union_le (CommonPure G s x y \ Removed ψ y r) (Removed ψ y r)
  omega

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.cross_targets_le_two
#print axioms Main7A2.AuditSpecial.TwoProjection.removed_le_one
#print axioms Main7A2.AuditSpecial.TwoProjection.joint_loss_from_cleared
#print axioms Main7A2.AuditSpecial.TwoProjection.joint_loss_present
