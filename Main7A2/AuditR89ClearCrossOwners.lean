import Main7A2.AuditR89SpareCovered
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.TwoProjection
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {s x : V}

/-- Eliminate all live cross-owner pairs for one common colour,
preserving the other common vacancies and the specified presence. -/
theorem kill_colour (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (hK2 : K.card ≤ 2) (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5)
    {y : V} (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {c r : Fin 7}
    (hcc : c ∈ commonPresent φ) (hr : r ∈ commonPresent φ) (hpr : ¬ φ.Missing y r) :
    ∃ ψ : ProperEdgeColouring (FanRoot G s x) 7,
      commonPresent ψ = commonPresent φ ∧ ¬ ψ.Missing y r ∧
      (∀ v ∈ K, ¬ (ψ.Missing v c ∧ ψ.Missing (owner v) c)) ∧
      (∀ v a, a ∈ commonPresent φ → a ≠ c → (ψ.Missing v a ↔ φ.Missing v a)) := by
  classical
  have roots (v : V) (hv : v ∈ K) : v ≠ s ∧ v ≠ x := by
    obtain ⟨hvx,hvN⟩ := mem_erase.mp (hK hv)
    exact ⟨((G.mem_neighborFinset s v).1 hvN).ne.symm,hvx⟩
  have step (T : ProperEdgeColouring (FanRoot G s x) 7)
      (hT : commonPresent T = commonPresent φ) (hpT : ¬ T.Missing y r)
      {t u : V} (ht : t ∈ K) (hus : u ≠ s) (hux : u ≠ x)
      (hu : 5 ≤ G.degree u) (htu : t ≠ u)
      (htc : T.Missing t c) (huc : T.Missing u c) :
      ∃ U : ProperEdgeColouring (FanRoot G s x) 7,
        commonPresent U = commonPresent φ ∧ ¬ U.Missing y r ∧
        (¬ U.Missing t c ∨ ¬ U.Missing u c) ∧
        (∀ v ∈ K, ¬ T.Missing v c → ¬ U.Missing v c) ∧
        (∀ v a, a ∈ commonPresent φ → a ≠ c → (U.Missing v a ↔ T.Missing v a)) := by
    have hccT : c ∈ commonPresent T := hT.symm ▸ hcc
    obtain ⟨m,hm,hmK,hmu,hmy⟩ := spare_covered T hc e hs hx K hK hK6 hK2
      ht hus hux hu hys hyx (by omega) hccT htc huc
    obtain ⟨U,hU,hpair,hkeep,hfix⟩ := separated_pair_swap T hc e
      (roots t ht).1 (roots t ht).2 hus hux htu hccT hm htc huc (hmK t ht) hmu
    have hother (a : Fin 7) (ha : a ∈ commonPresent φ) : a ≠ m := by
      intro he
      exact (mem_sdiff.mp hm).2 (hT.symm ▸ (he ▸ ha))
    refine ⟨U,hU.trans hT,?_,hpair,fun v hv => hkeep v (hmK v hv),?_⟩
    · by_cases h : r = c
      · subst r
        exact hkeep y hmy hpT
      · exact fun hn => hpT ((hfix y r h (hother r hr)).1 hn)
    · exact fun v a ha hn => hfix v a hn (hother a ha)
  have unique_table : ∃ T : ProperEdgeColouring (FanRoot G s x) 7,
      commonPresent T = commonPresent φ ∧ ¬ T.Missing y r ∧
      (∀ t ∈ K, ∀ u ∈ K, T.Missing t c → T.Missing u c → t = u) ∧
      (∀ v a, a ∈ commonPresent φ → a ≠ c → (T.Missing v a ↔ φ.Missing v a)) := by
    by_cases h : ∃ t ∈ K, ∃ u ∈ K, t ≠ u ∧ φ.Missing t c ∧ φ.Missing u c
    · obtain ⟨t,ht,u,hu,htu,htc,huc⟩ := h
      have hrep : ∀ v ∈ K, v = t ∨ v = u := by
        intro v hv
        by_cases hvt : v = t
        · exact .inl hvt
        · have hcard : (K.erase t).card ≤ 1 := by rw [card_erase_of_mem ht]; omega
          exact .inr (card_le_one.mp hcard v (mem_erase.mpr ⟨hvt,hv⟩)
            u (mem_erase.mpr ⟨htu.symm,hu⟩))
      obtain ⟨U,hU,hpy,hpair,_,hfix⟩ := step φ rfl hpr ht (roots u hu).1
        (roots u hu).2 (by rw [hK6 u hu]; decide) htu htc huc
      refine ⟨U,hU,hpy,?_,hfix⟩
      intro v hv w hw hvc hwc
      rcases hrep v hv with rfl | rfl <;> rcases hrep w hw with rfl | rfl
      · rfl
      · exact False.elim (hpair.elim (fun h => h hvc) (fun h => h hwc))
      · exact False.elim (hpair.elim (fun h => h hwc) (fun h => h hvc))
      · rfl
    · refine ⟨φ,rfl,hpr,?_,fun _ _ _ _ => Iff.rfl⟩
      intro t ht u hu htc huc
      by_contra hn
      exact h ⟨t,ht,u,hu,hn,htc,huc⟩
  obtain ⟨T,hT,hpT,hunique,hfixT⟩ := unique_table
  by_cases hlive : ∃ t ∈ K, T.Missing t c ∧ T.Missing (owner t) c
  · obtain ⟨t,ht,htc,hoc⟩ := hlive
    obtain ⟨hos,hox,ho5⟩ := ho t ht
    have hto : t ≠ owner t := by intro h; have hh := hK6 t ht; rw [h] at hh; omega
    obtain ⟨U,hU,hpU,hpair,hkeep,hfixU⟩ := step T hT hpT ht hos hox (by omega) hto htc hoc
    refine ⟨U,hU,hpU,?_,fun v a ha hn => (hfixU v a ha hn).trans (hfixT v a ha hn)⟩
    intro v hv hl
    by_cases he : v = t
    · subst v
      exact hpair.elim (fun h => h hl.1) (fun h => h hl.2)
    · have hp : ¬ T.Missing v c := fun h => he (hunique v hv t ht h htc)
      exact hkeep v hv hp hl.1
  · exact ⟨T,hT,hpT,fun v hv h => hlive ⟨v,hv,h⟩,hfixT⟩

/-- Both common colours are cleared in one actual table, with
one specified common presence protected throughout. -/
theorem clear_cross_owners (hc : SevenCritical G) (e : G.Adj s x)
    (hs : G.degree s = 6) (hx : G.degree x = 5)
    (K : Finset V) (hK : K ⊆ Stems G s x) (hK6 : ∀ v ∈ K, G.degree v = 6)
    (hK2 : K.card ≤ 2) (owner : V → V)
    (ho : ∀ v ∈ K, owner v ≠ s ∧ owner v ≠ x ∧ G.degree (owner v) = 5)
    {y : V} (hys : y ≠ s) (hyx : y ≠ x) (hy : G.degree y = 5)
    (φ : ProperEdgeColouring (FanRoot G s x) 7) {r : Fin 7}
    (hr : r ∈ commonPresent φ) (hpr : ¬ φ.Missing y r) :
    ∃ ψ : ProperEdgeColouring (FanRoot G s x) 7,
      commonPresent ψ = commonPresent φ ∧ ¬ ψ.Missing y r ∧
      ∀ v ∈ K, ∀ c ∈ commonPresent ψ, ¬ (ψ.Missing v c ∧ ψ.Missing (owner v) c) := by
  classical
  have hh := commonPresent_card hc e φ
  have ht : (commonPresent φ).card = 2 := by omega
  obtain ⟨c,d,hcd,he⟩ := card_eq_two.mp ht
  have hc' : c ∈ commonPresent φ := by rw [he]; simp
  have hd' : d ∈ commonPresent φ := by rw [he]; simp
  obtain ⟨T,hT,hpT,hkillT,_⟩ := kill_colour hc e hs hx K hK hK6 hK2 owner ho
    hys hyx hy φ hc' hr hpr
  obtain ⟨U,hU,hpU,hkillU,hfixU⟩ := kill_colour hc e hs hx K hK hK6 hK2 owner ho
    hys hyx hy T (hT.symm ▸ hd') (hT.symm ▸ hr) hpT
  refine ⟨U,hU.trans hT,hpU,?_⟩
  intro v hv a ha hl
  rw [hU,hT,he] at ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with ha | ha
  · rw [ha] at hl
    exact hkillT v hv ⟨(hfixU v c (hT.symm ▸ hc') hcd).1 hl.1,
      (hfixU (owner v) c (hT.symm ▸ hc') hcd).1 hl.2⟩
  · rw [ha] at hl
    exact hkillU v hv hl

end Main7A2.AuditSpecial.TwoProjection
#print axioms Main7A2.AuditSpecial.TwoProjection.kill_colour
#print axioms Main7A2.AuditSpecial.TwoProjection.clear_cross_owners
