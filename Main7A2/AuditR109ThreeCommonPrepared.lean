import Main7A2.AuditR109ThreeArcExit
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z : V}

variable (w : Fin 3 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))

/-- Actual root and exterior incidences, not a hypothetical colour
table. A terminal preparation gives the endpoint vacancies and
the internal equalities needed for physical path reversal. -/
def Ready (φ : ProperEdgeColouring (FanRoot G x s) 7) : Prop :=
  (∃ i, φ.Missing s (φ.colour (f i)) ∧ φ.Missing z (φ.colour (f i)) ∧
        φ.Missing x (φ.colour (g i))) ∨
  (∃ i j, i ≠ j ∧ φ.Missing s (φ.colour (f i)) ∧ φ.Missing z (φ.colour (f i)) ∧
      φ.colour (g i) = φ.colour (f j) ∧ φ.Missing x (φ.colour (g j))) ∨
  (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      φ.Missing s (φ.colour (f i)) ∧ φ.Missing z (φ.colour (f i)) ∧
      φ.colour (g i) = φ.colour (f j) ∧ φ.colour (g j) = φ.colour (f k) ∧
      φ.Missing x (φ.colour (g k)))

theorem prepare_three_common (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hw : Function.Injective w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c)) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7, Ready w f g ψ := by
  classical
  let A := φ.retainedMissing univ x
  let B := φ.retainedMissing univ s
  let R := commonPresent φ
  let a : Fin 3 → Fin 7 := fun i => φ.colour (f i)
  let b : Fin 3 → Fin 7 := fun i => φ.colour (g i)
  have ha : Function.Injective a := by
    intro i j h
    by_contra hn
    exact φ.proper (f i) (f j) (fun he => hn (hw he)) h
  have hb : Function.Injective b := by
    intro i j h
    by_contra hn
    exact φ.proper (g i) (g j) (fun he => hn (hw he)) h
  have hRc : R.card = 2 := by
    have h := commonPresent_card hc e φ
    rw [dx,ds] at h
    change R.card + 9 = 5 + 6 at h
    omega
  have hA : ∀ c ∈ A, φ.Missing x c := fun c hm => (mem_filter.mp hm).2
  have hB : ∀ c ∈ B, φ.Missing s c := fun c hm => (mem_filter.mp hm).2
  have hAc : A.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + A.card = 7 + 1 at h
    omega
  have hBc : B.card = 2 := by
    have h := φ.degree_add_fanMissing e s
    simp only [ds,or_true,ite_true] at h
    change 6 + B.card = 7 + 1 at h
    omega
  have hC (c : Fin 7) : c ∉ R ↔ c ∈ A ∪ B := by
    simp only [R,commonPresent,mem_filter,mem_univ,true_and,not_and_or,not_not,A,B,mem_union,retainedMissing]
  have hvC : ∃ c ∈ A ∪ B, φ.Missing z c := by
    obtain ⟨c,hcz,hcx | hcs⟩ := hv
    · exact ⟨c,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hcx⟩),hcz⟩
    · exact ⟨c,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hcs⟩),hcz⟩
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < A.card by omega)
  have prepare (i j : Fin 3) (hi : a i ∉ R) (hj : b j ∉ R) :
      ∃ ψ : ProperEdgeColouring (FanRoot G x s) 7,
        Stable (z := z) φ ψ (A ∪ B) ∧
        ψ.Missing s (ψ.colour (f i)) ∧ ψ.Missing z (ψ.colour (f i)) ∧
        ψ.Missing x (ψ.colour (g j)) := by
    have hiB : a i ∈ B := by
      rcases mem_union.mp ((hC _).1 hi) with h | h
      · exact False.elim (hA _ h (f i) rfl)
      · exact h
    obtain ⟨ψ,hs,hcol,hmiss⟩ := prepare_terminal hc e φ hzx hzs hA hB
      (by omega) (by omega) (g j) ((hC _).1 hj) hm hiB hvC
    have hfix : ψ.colour (f i) = a i := hs.2.2.1 _ _
    refine ⟨ψ,hs,?_,?_,?_⟩
    · rw [hfix]; exact (hs.2.1 _).2 (hB _ hiB)
    · rw [hfix]; exact hmiss
    · rw [hcol]; exact (hs.1 _).2 (hA _ hm)
  have link {ψ : ProperEdgeColouring (FanRoot G x s) 7} (hs : Stable (z := z) φ ψ (A ∪ B))
      {i j : Fin 3} (hi : b i ∈ R) (hij : b i = a j) :
      ψ.colour (g i) = ψ.colour (f j) := by
    have hout : b i ∉ A ∪ B := fun h => ((hC _).2 h) hi
    exact (hs.2.2.2.2.1 _ _ _ hout).trans (hij.trans (hs.2.2.1 _ _).symm)
  rcases three_arrows_exit a b R ha hb hRc with h | h | h
  · obtain ⟨i,hi,hb⟩ := h
    obtain ⟨ψ,_,hs,hz,hx⟩ := prepare i i hi hb
    exact ⟨ψ,.inl ⟨i,hs,hz,hx⟩⟩
  · obtain ⟨i,j,hi,hbi,hij,hbj⟩ := h
    have hij' : i ≠ j := fun he => hi (he.symm ▸ (hij ▸ hbi))
    obtain ⟨ψ,hst,hs,hz,hx⟩ := prepare i j hi hbj
    exact ⟨ψ,.inr (.inl ⟨i,j,hij',hs,hz,link hst hbi hij,hx⟩)⟩
  · obtain ⟨i,j,k,hi,hbi,hij,hbj,hjk,hbk⟩ := h
    have hij' : i ≠ j := fun he => hi (he.symm ▸ (hij ▸ hbi))
    have hik' : i ≠ k := fun he => hi (he.symm ▸ (hjk ▸ hbj))
    have hjk' : j ≠ k := by
      intro he
      have hh : b j = b i := hjk.trans (by rw [← he,← hij])
      exact hij' (hb hh).symm
    obtain ⟨ψ,hst,hs,hz,hx⟩ := prepare i k hi hbk
    exact ⟨ψ,.inr (.inr ⟨i,j,k,hij',hik',hjk',hs,hz,link hst hbi hij,link hst hbj hjk,hx⟩)⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.prepare_three_common
