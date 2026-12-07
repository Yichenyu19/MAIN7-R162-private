import Main7A2.AuditR84R66BoundaryRouting
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.PaletteBoundary
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

theorem cross_away (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) {c d : Fin 7}
    (hc : ¬ T.col.Missing z c) (hd : T.col.Missing z d)
    (hcross : ¬ SameSide A c d) : ¬ (T.col.twoColour c d).Reachable z u := by
  by_cases hca : c ∈ A
  · exact endpoint_away T hcover hu hz hca (fun h => hcross (iff_of_true hca h)) (.inr ⟨hc,hd⟩)
  · have hda : d ∈ A := by
      by_contra h
      exact hcross (iff_of_false hca h)
    have h := endpoint_away T hcover hu hz hda hca (.inl ⟨hd,hc⟩)
    intro hl
    apply h
    have he : T.col.twoColour c d = T.col.twoColour d c := by
      ext v w
      constructor <;> rintro ⟨e,he⟩ <;> exact ⟨e,he.symm⟩
    exact he ▸ hl

theorem other_missing (T : BoundaryTable H D u A)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card) (e : Fin 7) :
    ∃ d, d ≠ e ∧ T.col.Missing z d := by
  classical
  obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e}:Finset (Fin 7)).card < (T.col.retainedMissing univ z).card by simp; omega)
  exact ⟨d,fun he => hn (by simp [he]),(mem_filter.mp hd).2⟩

/-- If the middle colour belongs to the root's missing palette,
it cannot also be missing at the exterior endpoint. -/
theorem middle_missing_complement (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card)
    (he : T.col.colour l₂ ∉ A) : ¬ T.col.Missing z (T.col.colour l₂) := by
  classical
  intro hm
  let e := T.col.colour l₂
  let p := T.col.colour l₁
  have hp := stem_mem T l₁
  obtain ⟨d,hd,hdm⟩ := other_missing T hVac e
  obtain ⟨U,hU,hpU⟩ := route_token T hcover hu hz hA l₃ hm hdm hd
    (fun h => he (h ▸ hp))
  have hp1 := hU.2.1 v l₁
  have he2 := hU.2.2 v w l₂ rfl
  have hsep := endpoint_away U hcover hu hz hp he
    (.inr ⟨fun h => h l₃ hpU,hU.1⟩)
  have h₁ : (U.col.twoColour p e).Adj u v := ⟨l₁,.inl hp1⟩
  have h₂ : (U.col.twoColour p e).Adj v w := ⟨l₂,.inr he2⟩
  have h₃ : (U.col.twoColour p e).Adj z w := ⟨l₃,.inl hpU⟩
  exact hsep (h₃.reachable.trans (h₂.reachable.symm.trans h₁.reachable.symm))

/-- Missing colour cardinality is fixed by the actual graph. -/
theorem vacancy_card_eq (T U : BoundaryTable H D u A) :
    (T.col.retainedMissing univ z).card = (U.col.retainedMissing univ z).card := by
  classical
  letI : DecidableRel H.Adj := Classical.decRel _
  have h := T.col.degree_retained_add_missing univ z
  have h' := U.col.degree_retained_add_missing univ z
  have hT : (T.col.retainedGraph univ).degree z = H.degree z := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,T.col.retainedGraph_univ]
  have hU : (U.col.retainedGraph univ).degree z = H.degree z := by
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [SimpleGraph.mem_neighborFinset,U.col.retainedGraph_univ]
  rw [hT] at h
  rw [hU] at h'
  omega

/-- In every actual table the middle colour is present at z. -/
theorem middle_not_missing (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {v w : V} (l₁ : H.Adj u v) (l₂ : H.Adj v w) (l₃ : H.Adj z w)
    (hVac : 2 ≤ (T.col.retainedMissing univ z).card) :
    ¬ T.col.Missing z (T.col.colour l₂) := by
  classical
  intro hm
  let e := T.col.colour l₂
  by_cases he : e ∈ A
  · obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
      (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
    obtain ⟨d,hd,hdm⟩ := other_missing T hVac e
    have hbe : b ≠ e := fun h => hb (h.symm ▸ he)
    obtain ⟨U,hU,hbU⟩ := route_token T hcover hu hz hA l₃ hm hdm hd hbe
    have hsep := cross_away U hcover hu hz (show ¬ U.col.Missing z b from fun h => h l₃ hbU)
      hU.1 (fun h => hb (h.mpr he))
    let W : BoundaryTable H D u A := ⟨U.col.kempeSwap b e z,
      fun c => (U.col.missing_kempeSwap_of_not_reachable b e c z u hsep).trans (U.miss c)⟩
    have h₃ : (U.col.twoColour b e).Adj z w := ⟨l₃,.inl hbU⟩
    have h₂ : (U.col.twoColour b e).Adj v w := ⟨l₂,.inr (hU.2.2 v w l₂ rfl)⟩
    have hmid : W.col.colour l₂ = b := by
      change (U.col.kempeSwap b e z).colour l₂ = b
      rw [U.col.kempeSwap_colour_of_reachable b e l₂ (h₃.reachable.trans h₂.reachable.symm),
        hU.2.2 v w l₂ rfl,Equiv.swap_apply_right]
    have hmb : W.col.Missing z b :=
      (U.col.missing_kempeSwap b e b z z SimpleGraph.Reachable.rfl).2
        (by rw [Equiv.swap_apply_left]; exact hU.1)
    have hVW : 2 ≤ (W.col.retainedMissing univ z).card := vacancy_card_eq T W ▸ hVac
    exact middle_missing_complement W hcover hu hz hA l₁ l₂ l₃ hVW
      (hmid.symm ▸ hb) (hmid.symm ▸ hmb)
  · exact middle_missing_complement T hcover hu hz hA l₁ l₂ l₃ hVac he hm

end Main7A2.AuditSpecial.PaletteBoundary
#print axioms Main7A2.AuditSpecial.PaletteBoundary.middle_missing_complement
#print axioms Main7A2.AuditSpecial.PaletteBoundary.middle_not_missing
