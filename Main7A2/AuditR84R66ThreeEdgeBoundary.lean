import Main7A2.AuditR84R66MiddleColour
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.PaletteBoundary
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

/-- Free a chosen colour with no protected terminal token. -/
theorem vacate_colour (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    (p d : Fin 7) (hd : T.col.Missing z d) :
    ∃ U : BoundaryTable H D u A, U.col.Missing z p ∧
      ∀ v (l : H.Adj u v), U.col.colour l = T.col.colour l := by
  classical
  by_cases hp : T.col.Missing z p
  · exact ⟨T,hp,fun _ _ => rfl⟩
  by_cases hcross : ¬ SameSide A p d
  · obtain ⟨U,hr,hm,_,_⟩ := slide_cross T hcover hu hz hp hd hcross
    exact ⟨U,(hm p).2 (by rw [Equiv.swap_apply_left]; exact hd),hr⟩
  have hs : SameSide A p d := not_not.mp hcross
  have hop : ∃ b : Fin 7, ¬ SameSide A p b := by
    by_cases h : p ∈ A
    · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
        (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
      exact ⟨b,fun h' => hb (h'.mp h)⟩
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < A.card by omega)
      exact ⟨b,fun h' => h (h'.mpr hb)⟩
  obtain ⟨b,hb⟩ := hop
  have finish (R : BoundaryTable H D u A) (hpR : ¬ R.col.Missing z p)
      (hbR : R.col.Missing z b) :
      ∃ U : BoundaryTable H D u A, U.col.Missing z p ∧
        ∀ v (l : H.Adj u v), U.col.colour l = R.col.colour l := by
    obtain ⟨U,hr,hm,_,_⟩ := slide_cross R hcover hu hz hpR hbR hb
    exact ⟨U,(hm p).2 (by rw [Equiv.swap_apply_left]; exact hbR),hr⟩
  by_cases hbm : T.col.Missing z b
  · exact finish T hp hbm
  have hbd : ¬ SameSide A b d := fun h => hb (hs.trans h.symm)
  have hbp : b ≠ p := fun h => hb (h ▸ Iff.rfl)
  have hdp : d ≠ p := fun h => hp (h ▸ hd)
  obtain ⟨R,hr,hm,_,_⟩ := slide_cross T hcover hu hz hbm hd hbd
  have hpR : ¬ R.col.Missing z p := by
    intro h
    have h' := (hm p).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hbp.symm hdp.symm] at h'
    exact hp h'
  obtain ⟨U,hpU,hrU⟩ := finish R hpR ((hm b).2 (by rw [Equiv.swap_apply_left]; exact hd))
  exact ⟨U,hpU,fun v l => (hrU v l).trans (hr v l)⟩

/-- Once the first colour is vacant and the middle colour is in
the root's missing palette, the root component protects that
middle edge and yields the final contradiction. -/
theorem finish_three_path (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card)
    (hp : T.col.Missing z (T.col.colour l₁)) (he : T.col.colour l₂ ∉ A) : False := by
  classical
  let p := T.col.colour l₁
  let e := T.col.colour l₂
  have hpA := stem_mem T l₁
  have hep : ¬ T.col.Missing z e := middle_not_missing T hcover hu hz hA l₁ l₂ l₃ hVac
  have sep := cross_away T hcover hu hz hep hp (fun h => he (h.mpr hpA))
  let U : BoundaryTable H D u A := ⟨T.col.kempeSwap e p z,
    fun c => (T.col.missing_kempeSwap_of_not_reachable e p c z u sep).trans (T.miss c)⟩
  have h₁ : (T.col.twoColour e p).Adj u v := ⟨l₁,.inr rfl⟩
  have hv : ¬ (T.col.twoColour e p).Reachable z v := fun h => sep (h.trans h₁.reachable.symm)
  have hmid : U.col.colour l₂ = e := T.col.kempeSwap_colour_of_not_reachable e p l₂ hv
  have hm : U.col.Missing z e :=
    (T.col.missing_kempeSwap e p e z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hp)
  exact middle_not_missing U hcover hu hz hA l₁ l₂ l₃ (vacancy_card_eq T U ▸ hVac)
    (hmid.symm ▸ hm)

/-- R66 three-edge palette boundary, at a root with exactly three
missing colours and an exterior endpoint with at least two.
No abstract path-exchange premise is left. -/
theorem three_edge_no_two_missing (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card) : False := by
  classical
  let p := T.col.colour l₁
  obtain ⟨d,_,hd⟩ := other_missing T hVac p
  obtain ⟨R,hpR,hr⟩ := vacate_colour T hcover hu hz hA p d hd
  have hVR : 2 ≤ (R.col.retainedMissing univ z).card := vacancy_card_eq T R ▸ hVac
  have hpa : p ∈ A := stem_mem T l₁
  have hfirst : R.col.colour l₁ = p := hr v l₁
  by_cases heR : R.col.colour l₂ ∈ A
  · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
    obtain ⟨d',hd',hdm'⟩ := other_missing R hVR p
    have hmidR := middle_not_missing R hcover hu hz hA l₁ l₂ l₃ hVR
    obtain ⟨S,hbS,hpS,hs,_,_⟩ := free_position R hcover hu hz hA hpR hdm' hd' hmidR
      (show b ≠ p from fun h => hb (h.symm ▸ hpa))
      (show b ≠ R.col.colour l₂ from fun h => hb (h.symm ▸ heR))
    have hVS : 2 ≤ (S.col.retainedMissing univ z).card := vacancy_card_eq R S ▸ hVR
    have hfirstS : S.col.colour l₁ = p := (hs v l₁).trans hfirst
    by_cases heS : S.col.colour l₂ ∈ A
    · let e := S.col.colour l₂
      have hep := middle_not_missing S hcover hu hz hA l₁ l₂ l₃ hVS
      have sep := cross_away S hcover hu hz hep hbS (fun h => hb (h.mp heS))
      let U : BoundaryTable H D u A := ⟨S.col.kempeSwap e b z,
        fun c => (S.col.missing_kempeSwap_of_not_reachable e b c z u sep).trans (S.miss c)⟩
      have hVU : 2 ≤ (U.col.retainedMissing univ z).card := vacancy_card_eq S U ▸ hVS
      have hEm : U.col.Missing z e :=
        (S.col.missing_kempeSwap e b e z z SimpleGraph.Reachable.rfl).2
          (by rw [Equiv.swap_apply_left]; exact hbS)
      have hmid : U.col.colour l₂ = b := by
        by_cases hl : (S.col.twoColour e b).Reachable z v
        · change (S.col.kempeSwap e b z).colour l₂ = b
          rw [S.col.kempeSwap_colour_of_reachable e b l₂ hl,Equiv.swap_apply_left]
        · have hh : U.col.colour l₂ = e := S.col.kempeSwap_colour_of_not_reachable e b l₂ hl
          exact False.elim (middle_not_missing U hcover hu hz hA l₁ l₂ l₃ hVU (hh.symm ▸ hEm))
      have hpe : p ≠ e := fun h => hep (show S.col.Missing z e from h ▸ hpS)
      have hpb : p ≠ b := fun h => hb (h ▸ hpa)
      have hpU : U.col.Missing z p :=
        (S.col.missing_kempeSwap e b p z z SimpleGraph.Reachable.rfl).2
          (by rw [Equiv.swap_apply_of_ne_of_ne hpe hpb]; exact hpS)
      have hfirstU : U.col.colour l₁ = p :=
        (S.col.kempeSwap_colour_of_not_reachable e b l₁ sep).trans hfirstS
      exact finish_three_path U hcover hu hz hA l₁ l₂ l₃ hVU (hfirstU.symm ▸ hpU) (hmid.symm ▸ hb)
    · exact finish_three_path S hcover hu hz hA l₁ l₂ l₃ hVS (hfirstS.symm ▸ hpS) heS
  · exact finish_three_path R hcover hu hz hA l₁ l₂ l₃ hVR (hfirst.symm ▸ hpR) heR

end Main7A2.AuditSpecial.PaletteBoundary
#print axioms Main7A2.AuditSpecial.PaletteBoundary.vacate_colour
#print axioms Main7A2.AuditSpecial.PaletteBoundary.three_edge_no_two_missing
