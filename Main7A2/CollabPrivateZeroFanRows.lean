import Main7A2.CollabPrivateFanLock
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x s z t : V}
variable (w : Fin 2 → V)
variable (f : ∀ i, (FanRoot G x s).Adj x (w i))
variable (g : ∀ i, (FanRoot G x s).Adj z (w i))
include g

/-- In a zero-overlap table with the private fan, every common
row has a common-palette tail. A single exterior exchange would
otherwise give a forbidden covered-to-covered row. -/
theorem collab_zero_fan_tails (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hts : t ≠ s) (htz : t ≠ z) (hw : Function.Injective w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ha : φ.Missing s (φ.colour l))
    {r : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hz : ∀ c, φ.Missing z c ↔ c ∈ commonPresent φ)
    (i : Fin 2) : φ.colour (f i) ∈ commonPresent φ := by
  classical
  by_contra htail
  have hhead : φ.colour (g i) ∉ commonPresent φ := fun h => (hz _).2 h (g i) rfl
  let M := φ.retainedMissing univ x
  have hMc : M.card = 3 := by
    have h := φ.degree_add_fanMissing e x
    simp only [dx,true_or,ite_true] at h
    change 5 + M.card = 7+1 at h
    omega
  obtain ⟨m,hm,hmn⟩ := exists_mem_notMem_of_card_lt_card
    (show ({φ.colour (g i)}:Finset (Fin 7)).card < M.card by simp; omega)
  have hm' := (mem_filter.mp hm).2
  have hmr : m ∉ commonPresent φ := fun h => (mem_filter.mp h).2.1 hm'
  have hnm : φ.colour (g i) ≠ m := fun h => hmn (by simp [h])
  have hnr : φ.colour (g i) ≠ r := fun h => hhead (h.symm ▸ hr)
  obtain ⟨ψ,hx,hs,hfix,_,hzcol,hzmiss⟩ :=
    collab_private_fan_exterior_swap hc e hts htz hzx φ l ha hm' hr hrt
      (.inl ⟨(hz r).2 hr,fun h => hmr ((hz m).1 h)⟩)
  have hsame (c : Fin 7) : c ∈ commonPresent ψ ↔ c ∈ commonPresent φ := by
    simp only [commonPresent,mem_filter,mem_univ,true_and,hx,hs]
  have hmz : ψ.Missing z m := (hzmiss m).2 (by rw [Equiv.swap_apply_right]; exact (hz r).2 hr)
  have hf' : ψ.colour (f i) ∉ commonPresent ψ := by
    intro h
    exact htail ((hsame _).1 (hfix _ (f i) ▸ h))
  have hg' : ψ.colour (g i) ∉ commonPresent ψ := by
    intro h
    have hcol : ψ.colour (g i) = φ.colour (g i) :=
      (hzcol _ _).trans (Equiv.swap_apply_of_ne_of_ne hnr hnm)
    exact hhead ((hsame _).1 (hcol ▸ h))
  exact no_exit_two w f g hc e dx ds hzx hzs hn hw ψ
    ⟨m,hmz,.inl ((hx m).2 hm')⟩ i i hf' hg' (.inl rfl)

/-- Every common-present colour occurs as one of the two actual
common-row tails in a zero-overlap private-fan table. -/
theorem collab_zero_fan_row (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hts : t ≠ s) (htz : t ≠ z) (hw : Function.Injective w)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (ha : φ.Missing s (φ.colour l))
    {r : Fin 7} (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hz : ∀ c, φ.Missing z c ↔ c ∈ commonPresent φ) :
    ∃ i, φ.colour (f i) = r := by
  classical
  let a : Fin 2 → Fin 7 := fun i => φ.colour (f i)
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hh
    exact φ.proper (f i) (f j) (fun he => hh (hw he)) hij
  have hsub : univ.image a ⊆ commonPresent φ := by
    intro c hc'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc'
    exact collab_zero_fan_tails w f g hc e dx ds hzx hzs hn hts htz hw φ l ha hr hrt hz i
  have hcard := commonPresent_card hc e φ
  rw [dx,ds] at hcard
  have heq := eq_of_subset_of_card_le hsub (by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin]
    omega)
  obtain ⟨i,_,hi⟩ := mem_image.mp (heq.symm ▸ hr)
  exact ⟨i,hi⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_zero_fan_tails
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_zero_fan_row
