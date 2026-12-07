import Main7A2.AuditR114DoublePalette
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t q : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

include f g in
theorem double_terminal_common (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hz : φ.retainedMissing univ z = φ.retainedMissing univ s)
    {b : Fin 7} (hbt : φ.Missing t b) : b ∈ commonPresent φ := by
  classical
  by_contra hR
  have hbC : φ.Missing x b ∨ φ.Missing s b := by
    by_cases hm : φ.Missing x b
    · exact .inl hm
    · right
      by_contra hn'
      exact hR (mem_filter.mpr ⟨mem_univ _,hm,hn'⟩)
  let N := φ.retainedMissing univ s
  have hNc : N.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + N.card = 7+1 at h
    omega
  obtain ⟨δ,hδ,hδb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({b}:Finset (Fin 7)).card < N.card by simp; omega)
  have hδs := (mem_filter.mp hδ).2
  have hδz : φ.Missing z δ := by
    have hh : δ ∈ φ.retainedMissing univ z := by rw [hz]; exact hδ
    exact (mem_filter.mp hh).2
  exact private_terminal_c w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq
    φ l j hbt hbC hδz (.inr hδs) (fun he => hδb (by simp [he]))

/-- Prepare the two-colour exchange while keeping both physical
common legs at the exterior owner fixed, as well as the root stars
and the private terminal's common-palette vacancy. -/
theorem double_prepare (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (hz : φ.retainedMissing univ z = φ.retainedMissing univ s)
    {r : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7, ∃ a m : Fin 7,
      ψ.Missing s a ∧ ψ.Missing z a ∧ ψ.Missing x m ∧ ψ.Missing z m ∧
      r ∈ commonPresent ψ ∧ ψ.Missing t r ∧ PrivatePrefix w f g ψ l a ∧
      (∀ i, ψ.colour (g i) = φ.colour (g i)) ∧
      (∀ i, ¬ ψ.Missing s (ψ.colour (g i))) := by
  classical
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 7+1 at h
    omega
  have hNc : N.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + N.card = 7+1 at h
    omega
  have hzN (c : Fin 7) (hc' : c ∈ N) : φ.Missing z c :=
    by
      have hh : c ∈ φ.retainedMissing univ z := by rw [hz]; exact hc'
      exact (mem_filter.mp hh).2
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < N.card by omega)
  have hvc := (mem_filter.mp hv).2
  have hv' : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c) :=
    ⟨v,hzN v hv,.inr hvc⟩
  obtain ⟨a,ha,hpre⟩ := actual_private_prefix w f g hc e dx ds hzx hzs hn hw htw hqw htq φ l j hv'
  obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a}:Finset (Fin 7)).card < N.card by simp; omega)
  have hba' : b ≠ a := fun he => hba (by simp [he])
  have hb' := (mem_filter.mp hb).2
  let L : Finset (Fin 7) := {φ.colour (g 0),φ.colour (g 1)}
  have hL : L.card ≤ 2 := by
    dsimp [L]
    by_cases h : φ.colour (g 0) = φ.colour (g 1)
    · simp [h]
    · simp [h]
  obtain ⟨m,hm,hmL⟩ := exists_mem_notMem_of_card_lt_card (show L.card < M.card by omega)
  have hm' := (mem_filter.mp hm).2
  have hma : m ≠ a := fun he => hc.no_seven_colour ⟨φ.restoreEdge a (he ▸ hm') ha⟩
  let D : Finset (Fin 7) := {m,b}
  have hD : ∀ c ∈ D, c ∉ commonPresent φ := by
    intro c h hR
    simp only [D,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact (mem_filter.mp hR).2.1 hm'
    · exact (mem_filter.mp hR).2.2 hb'
  obtain ⟨ψ,hs,hmz,_⟩ := global_cross hc e φ hzx hzs
    (A := D) (a := m) (b := b) (by simp [D]) (by simp [D]) (.inl ⟨hm',hb'⟩) (hzN b hb)
  have hkeep (i : Fin 2) : ψ.colour (g i) = φ.colour (g i) := by
    apply hs.2.2.2.2.1
    have hmi : φ.colour (g i) ≠ m := by
      intro h
      apply hmL
      fin_cases i <;> simp [L,← h]
    have hbi : φ.colour (g i) ≠ b := fun h => hzN b hb (g i) h
    simp [D,hmi,hbi]
  have haD : a ∉ D := by simp [D,hma.symm,hba'.symm]
  have haz : φ.Missing z a := hzN a (mem_filter.mpr ⟨mem_univ _,ha⟩)
  have hR' : r ∈ commonPresent ψ := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_univ _,fun h => h1 ((hs.1 r).1 h),fun h => h2 ((hs.2.1 r).1 h)⟩
  refine ⟨ψ,a,m,(hs.2.1 a).2 ha,(hs.2.2.2.2.2 z a haD).2 haz,
    (hs.1 m).2 hm',hmz,hR',(hs.2.2.2.2.2 t r (fun h => hD r h hr)).2 hrt,
    transport_private_prefix w f g hc e dx ds hzx hzs hn hw φ ψ l hD hs hv' ha hpre,hkeep,?_⟩
  intro i hh
  exact hzN _ (mem_filter.mpr ⟨mem_univ _,(hs.2.1 _).1 (hkeep i ▸ hh)⟩) (g i) rfl

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_terminal_common
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_prepare
