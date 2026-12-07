import Main7A2.AuditR84R66BoundarySlides
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.PaletteBoundary
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u z : V} {A : Finset (Fin 7)}

def Preserves (z : V) (T U : BoundaryTable H D u A) (e : Fin 7) : Prop :=
  U.col.Missing z e ∧
  (∀ v (l : H.Adj u v), U.col.colour l = T.col.colour l) ∧
  (∀ v w (l : H.Adj v w), T.col.colour l = e → U.col.colour l = e)

theorem Preserves.trans {T U W : BoundaryTable H D u A} {e : Fin 7}
    (h : Preserves z T U e) (h' : Preserves z U W e) :
    Preserves z T W e :=
  ⟨h'.1,fun v l => (h'.2.1 v l).trans (h.2.1 v l),
    fun v w l he => h'.2.2 v w l (h.2.2 v w l he)⟩

theorem slide_token (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) {w : V} (l : H.Adj z w)
    {e f b : Fin 7} (he : T.col.Missing z e) (hf : T.col.colour l = f)
    (hb : T.col.Missing z b) (hbe : b ≠ e) (hcross : ¬ SameSide A f b) :
    ∃ U : BoundaryTable H D u A, Preserves z T U e ∧
      U.col.colour l = b ∧ U.col.Missing z f := by
  have hfe : f ≠ e := fun h => he l (hf.trans h)
  obtain ⟨U,hr,hm,hl,hfix⟩ := slide_cross T hcover hu hz
    (show ¬ T.col.Missing z f from fun h => h l hf) hb hcross
  refine ⟨U,⟨(hm e).2 (by rw [Equiv.swap_apply_of_ne_of_ne hfe.symm hbe.symm]; exact he),
    hr,fun v w j hj => (hfix v w j (hj.trans_ne hfe.symm) (hj.trans_ne hbe.symm)).trans hj⟩,
    by rw [hl w l,hf,Equiv.swap_apply_left],(hm f).2 (by rw [Equiv.swap_apply_left]; exact hb)⟩

/-- Protected token routing on the actual seven-colour root table.
The missing position e and all edges with colour e stay fixed. -/
theorem route_token (T : BoundaryTable H D u A) (hcover : ElementaryCover H D)
    (hu : u ∈ D) (hz : z ∉ D) (hA : A.card = 4)
    {w : V} (l : H.Adj z w) {e d p : Fin 7}
    (he : T.col.Missing z e) (hd : T.col.Missing z d) (hde : d ≠ e)
    (hpe : p ≠ e) :
    ∃ U : BoundaryTable H D u A, Preserves z T U e ∧
      U.col.colour l = p := by
  classical
  let f := T.col.colour l
  have hf : ¬ T.col.Missing z f := fun h => h l rfl
  have hfe : f ≠ e := fun h => he l h
  by_cases hpf : p = f
  · exact ⟨T,⟨he,fun _ _ => rfl,fun _ _ _ h => h⟩,hpf.symm⟩
  obtain ⟨R,hpR,heR,hr,hfR,hfixR⟩ :=
    free_position T hcover hu hz hA he hd hde hf hpe hpf
  have hR : Preserves z T R e := ⟨heR,hr,hfixR⟩
  have hfR' := hfR w l rfl
  by_cases hsame : SameSide A f p
  · have hop : ∃ c : Fin 7, ¬ SameSide A f c := by
      by_cases h : f ∈ A
      · obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
          (show A.card < (univ : Finset (Fin 7)).card by simp [hA])
        exact ⟨c,fun hh => hc (hh.mp h)⟩
      · obtain ⟨c,hc⟩ := card_pos.mp (show 0 < A.card by omega)
        exact ⟨c,fun hh => h (hh.mpr hc)⟩
    obtain ⟨c,hc⟩ := hop
    obtain ⟨b,hb,hbe,_⟩ := side_spare hA c e p
    have hfb : ¬ SameSide A f b := fun h => hc (h.trans hb.symm)
    have hbf : b ≠ f := fun h => hfb (h ▸ Iff.rfl)
    obtain ⟨S,hbS,heS,hs,hfS,hfixS⟩ := free_position R hcover hu hz hA
      heR hpR hpe (fun h => h l hfR') hbe hbf
    have hS : Preserves z R S e := ⟨heS,hs,hfixS⟩
    obtain ⟨W,hW,hlW,hfW⟩ := slide_token S hcover hu hz l heS (hfS w l hfR') hbS hbe hfb
    have hpb : p ≠ b := fun h => hfb (h.symm ▸ hsame)
    obtain ⟨K,hpK,heK,hk,hbK,hfixK⟩ := free_position W hcover hu hz hA
      hW.1 hfW hfe (fun h => h l hlW) hpe hpb
    have hK : Preserves z W K e := ⟨heK,hk,hfixK⟩
    have hbp : ¬ SameSide A b p := fun h => hfb (hsame.trans h.symm)
    obtain ⟨U,hU,hlU,_⟩ := slide_token K hcover hu hz l heK (hbK w l hlW) hpK hpe hbp
    exact ⟨U,hR.trans (hS.trans (hW.trans (hK.trans hU))),hlU⟩
  · obtain ⟨U,hU,hlU,_⟩ := slide_token R hcover hu hz l heR hfR' hpR hpe hsame
    exact ⟨U,hR.trans hU,hlU⟩

end Main7A2.AuditSpecial.PaletteBoundary
#print axioms Main7A2.AuditSpecial.PaletteBoundary.route_token
