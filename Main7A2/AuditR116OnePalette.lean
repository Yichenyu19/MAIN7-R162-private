import Main7A2.AuditR115DoubleClosed
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

def NoDouble (G : SimpleGraph V) (x s z : V) : Prop :=
  ∀ φ : ProperEdgeColouring (FanRoot G x s) 7,
    ¬ (∀ c ∈ commonPresent φ, ¬ φ.Missing z c)

theorem noDouble_two (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (h : NoDouble G x s z)
    (φ : ProperEdgeColouring (FanRoot G x s) 7) {r t : Fin 7}
    (hrt : r ≠ t) (hr : r ∈ commonPresent φ) (ht : t ∈ commonPresent φ)
    (hpr : ¬ φ.Missing z r) (hpt : ¬ φ.Missing z t) : False := by
  classical
  have hc' := commonPresent_card hc e φ
  have hcard : (commonPresent φ).card = 2 := by omega
  have hsub : ({r,t}:Finset (Fin 7)) ⊆ commonPresent φ := by
    intro c hm
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with he | he
    · subst c; exact hr
    · subst c; exact ht
  have he := eq_of_subset_of_card_le hsub (by rw [hcard,card_pair hrt])
  apply h φ
  intro c hm
  rw [← he] at hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with h | h
  · subst c; exact hpr
  · subst c; exact hpt

theorem fixed_missing_iff {H : SimpleGraph V} (φ : ProperEdgeColouring H 7)
    (a b c : Fin 7) (v u : V) (hca : c ≠ a) (hcb : c ≠ b) :
    (φ.kempeSwap a b v).Missing u c ↔ φ.Missing u c := by
  by_cases h : (φ.twoColour a b).Reachable v u
  · rw [φ.missing_kempeSwap a b c v u h,Equiv.swap_apply_of_ne_of_ne hca hcb]
  · exact φ.missing_kempeSwap_of_not_reachable a b c v u h

theorem swap_present_both {H : SimpleGraph V} (φ : ProperEdgeColouring H 7)
    (a b : Fin 7) (v u : V) (ha : ¬ φ.Missing u a) (hb : ¬ φ.Missing u b) :
    ¬ (φ.kempeSwap a b v).Missing u a ∧ ¬ (φ.kempeSwap a b v).Missing u b := by
  by_cases h : (φ.twoColour a b).Reachable v u
  · constructor
    · intro hm
      exact hb (by simpa only [Equiv.swap_apply_left] using (φ.missing_kempeSwap a b a v u h).1 hm)
    · intro hm
      exact ha (by simpa only [Equiv.swap_apply_right] using (φ.missing_kempeSwap a b b v u h).1 hm)
  · exact ⟨fun hm => ha ((φ.missing_kempeSwap_of_not_reachable a b a v u h).1 hm),
      fun hm => hb ((φ.missing_kempeSwap_of_not_reachable a b b v u h).1 hm)⟩

/-- The vacant common colour and each presented root-deficit
colour have a forced opposite endpoint. -/
theorem one_root_link (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (hmax : NoDouble G x s z)
    (φ : ProperEdgeColouring (FanRoot G x s) 7) {r t a : Fin 7}
    (hrt : r ≠ t) (hr : r ∈ commonPresent φ) (ht : t ∈ commonPresent φ)
    (hpr : ¬ φ.Missing z r) (hmt : φ.Missing z t)
    (hpa : ¬ φ.Missing z a)
    {u : V} (hu : u = x ∨ u = s) (hma : φ.Missing u a) :
    (φ.twoColour t a).Reachable z u := by
  classical
  by_contra hn
  have hra : r ≠ a := by
    intro he
    rcases hu with h | h
    · subst u; exact (mem_filter.mp hr).2.1 (he.symm ▸ hma)
    · subst u; exact (mem_filter.mp hr).2.2 (he.symm ▸ hma)
  let ψ := φ.kempeSwap t a z
  have hr' : r ∈ commonPresent ψ := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_univ _,fun hm => h1 ((fixed_missing_iff φ t a r z x hrt hra).1 hm),
      fun hm => h2 ((fixed_missing_iff φ t a r z s hrt hra).1 hm)⟩
  have htx := (mem_filter.mp ht).2.1
  have hts := (mem_filter.mp ht).2.2
  have hroot (v : V) (hv : v = x ∨ v = s) : ¬ ψ.Missing v t := by
    have hvT : ¬ φ.Missing v t := by
      rcases hv with he | he
      · rw [he]; exact htx
      · rw [he]; exact hts
    by_cases he : v = u
    · subst v
      exact fun hm => hvT ((φ.missing_kempeSwap_of_not_reachable t a t z u hn).1 hm)
    · have hva : ¬ φ.Missing v a := by
        intro hm
        rcases hv with hv | hv <;> rcases hu with hu | hu
        · exact he (hv.trans hu.symm)
        · exact hc.no_seven_colour ⟨φ.restoreEdge a (hv ▸ hm) (hu ▸ hma)⟩
        · exact hc.no_seven_colour ⟨φ.restoreEdge a (hu ▸ hma) (hv ▸ hm)⟩
        · exact he (hv.trans hu.symm)
      exact (swap_present_both φ t a z v hvT hva).1
  have ht' : t ∈ commonPresent ψ := mem_filter.mpr ⟨mem_univ _,hroot x (.inl rfl),hroot s (.inr rfl)⟩
  exact noDouble_two hc e dx ds hmax ψ hrt hr' ht'
    (fun h => hpr ((fixed_missing_iff φ t a r z z hrt hra).1 h))
    (fun h => hpa (by simpa only [Equiv.swap_apply_left] using (φ.missing_kempeSwap t a t z z SimpleGraph.Reachable.rfl).1 h))

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.noDouble_two
#print axioms Main7A2.AuditSpecial.ProtectedRouting.fixed_missing_iff
#print axioms Main7A2.AuditSpecial.ProtectedRouting.swap_present_both
#print axioms Main7A2.AuditSpecial.ProtectedRouting.one_root_link
