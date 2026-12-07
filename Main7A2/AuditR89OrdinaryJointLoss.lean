import Main7A2.AuditR89JointLossPresent
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x y : V}

/-- If the exterior five-owner misses both common colours in
every true root table, the three vertices are an elementary
cover in every such table. No adjacency to the root is needed. -/
theorem cover_of_no_presence (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (h : ∀ (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7),
      c ∈ commonPresent φ → φ.Missing y c) :
    PaletteBoundary.ElementaryCover (FanRoot G s x) ({s,x,y}:Finset V) := by
  classical
  intro φ a
  have hcard := commonPresent_card hc e φ
  have hR : (commonPresent φ).card = 2 := by omega
  have hY := remote_missing_card e hys hyx φ
  have hsub : commonPresent φ ⊆ φ.retainedMissing univ y :=
    fun c hc' => mem_filter.mpr ⟨mem_univ _,h φ c hc'⟩
  have heq : commonPresent φ = φ.retainedMissing univ y :=
    eq_of_subset_of_card_le hsub (by rw [hY,hy,hR])
  have hiff : φ.Missing y a ↔ a ∈ commonPresent φ := by
    rw [heq]
    simp [retainedMissing]
  have hr : ¬ (φ.Missing s a ∧ φ.Missing x a) :=
    fun hh => hc.no_seven_colour ⟨φ.restoreEdge a hh.1 hh.2⟩
  by_cases ha : a ∈ commonPresent φ
  · refine ⟨y,⟨by simp,hiff.mpr ha⟩,?_⟩
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv.1 with he | he | he
    · exact False.elim ((mem_filter.mp ha).2.1 (he ▸ hv.2))
    · exact False.elim ((mem_filter.mp ha).2.2 (he ▸ hv.2))
    · exact he
  · have hm : φ.Missing s a ∨ φ.Missing x a := by
      by_contra hn
      push Not at hn
      exact ha (mem_filter.mpr ⟨mem_univ _,hn.1,hn.2⟩)
    rcases hm with hm | hm
    · refine ⟨s,⟨by simp,hm⟩,?_⟩
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv.1 with he | he | he
      · exact he
      · exact False.elim (hr ⟨hm,he ▸ hv.2⟩)
      · exact False.elim (ha (hiff.mp (he ▸ hv.2)))
    · refine ⟨x,⟨by simp,hm⟩,?_⟩
      intro v hv
      simp only [mem_insert,mem_singleton] at hv
      rcases hv.1 with he | he | he
      · exact False.elim (hr ⟨he ▸ hv.2,hm⟩)
      · exact he
      · exact False.elim (ha (hiff.mp (he ▸ hv.2)))

theorem ordinary_present (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5) :
    ∃ (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7),
      c ∈ commonPresent φ ∧ ¬ φ.Missing y c := by
  classical
  by_contra hn
  have hall (φ : ProperEdgeColouring (FanRoot G s x) 7) (c : Fin 7)
      (hc' : c ∈ commonPresent φ) : φ.Missing y c := by
    by_contra hp
    exact hn ⟨φ,c,hc',hp⟩
  exact (show SharedSixBoundary G s x y from
    ⟨e,hs,hx,hy,hys,hyx,cover_of_no_presence hc e hs hx hys hyx hy hall⟩).impossible hc hS

/-- In one actual table, the shared stem must be common whenever
the exterior five-owner presents any common colour. -/
theorem stem_common_of_present (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (hyx : y ≠ x) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7)
    (f : (FanRoot G s x).Adj s y) {r : Fin 7}
    (hr : r ∈ commonPresent φ) (hp : ¬ φ.Missing y r) :
    φ.colour f ∈ commonPresent φ := by
  classical
  by_contra hn
  have hstem : φ.Missing x (φ.colour f) := by
    by_contra hh
    exact hn (mem_filter.mpr ⟨mem_univ _,fun h => h f rfl,hh⟩)
  have hfan : φ.IsVizingFan ({y,x}:Finset V) :=
    .insert .root (by simp) (by simp [hyx]) f hstem
  have hms := φ.degree_add_fanMissing e s
  simp only [hs,true_or,ite_true] at hms
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (φ.retainedMissing univ s).card by omega)
  have hsub : φ.retainedMissing univ y ⊆ commonPresent φ := by
    intro c hc'
    have hm := (mem_filter.mp hc').2
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro hh
      exact hfan.no_common_missing_with_centre e hc.no_seven_colour
        (by simp : y ∈ ({y,x}:Finset V)) hh hm
    · intro hh
      exact hfan.missing_disjoint e hc.no_seven_colour (mem_filter.mp ha).2
        (by simp : x ∈ ({y,x}:Finset V)) (by simp : y ∈ ({y,x}:Finset V))
        hyx.symm hh hm
  have hR := commonPresent_card hc e φ
  have hY := remote_missing_card e f.ne.symm hyx φ
  have heq : φ.retainedMissing univ y = commonPresent φ :=
    eq_of_subset_of_card_le hsub (by omega)
  have hmem : r ∈ φ.retainedMissing univ y := heq.symm ▸ hr
  exact hp (mem_filter.mp hmem).2

/-- The full ordinary seven-degree joint cross-owner bound.
The additional loss is exact when the specified owner is
adjacent to the six-degree root. -/
theorem ordinary_joint_loss (hc : SevenCritical G) (hS : defectSum G ≤ 2)
    (e : G.Adj s x) (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5 ∧ G.Adj v (owner v))
    (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5) :
    1 + (DoubleLow G s x).card + (NonSix G s x).card + K.card +
      ((CommonPure G s x y).card - (if G.Adj s y then 0 else 1))
      ≤ (Pure G s x).card := by
  classical
  obtain ⟨φ,r,hr,hp⟩ := ordinary_present hc hS e hs hx hys hyx hy
  by_cases hey : G.Adj s y
  · obtain ⟨ψ,hψ,hpψ,hdead⟩ := clear_cross_owners hc e hs hx K hK hK6
      (cross_targets_le_two hc e hs hx K hK hK6) owner
      (fun v hv => ⟨(ho v hv).1,(ho v hv).2.1,(ho v hv).2.2.1⟩)
      hys hyx hy φ hr hp
    let f : (FanRoot G s x).Adj s y := (fanRoot_adj_of_ne hey.symm hys hyx).symm
    let c := ψ.colour f
    have hcc := stem_common_of_present hc e hs hx hyx hy ψ f (hψ.symm ▸ hr) hpψ
    have hpy : ¬ ψ.Missing y c := fun h => h f.symm (ψ.symmetric f.symm)
    have hh := joint_loss_from_cleared hc e hs hx K hK hK6 owner ho hys hyx hy ψ hcc hpy hdead
    have hre : CommonPure G s x y \ Removed ψ y c = CommonPure G s x y := by
      apply sdiff_eq_left.mpr
      apply disjoint_left.mpr
      intro w hw hrem
      obtain ⟨g,hg⟩ := (mem_filter.mp hrem).2
      have hws : w ≠ s := by
        intro he
        have hwS := (mem_filter.mp (mem_filter.mp hw).1).1
        exact ((G.mem_neighborFinset s w).1 (mem_erase.mp hwS).2).ne he.symm
      exact ψ.proper g f.symm hws (hg.trans (ψ.symmetric f.symm).symm)
    rw [hre] at hh
    simpa [hey] using hh
  · have hh := joint_loss_present hc e hs hx K hK hK6 owner ho hys hyx hy φ hr hp
    simpa [hey] using hh

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.cover_of_no_presence
#print axioms Main7A2.AuditSpecial.TwoProjection.ordinary_present
#print axioms Main7A2.AuditSpecial.TwoProjection.stem_common_of_present
#print axioms Main7A2.AuditSpecial.TwoProjection.ordinary_joint_loss
