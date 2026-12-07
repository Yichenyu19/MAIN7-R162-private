import Main7A2.AuditR77R66FourReceiversBound
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial
namespace PaletteBoundary
open NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {H : SimpleGraph V} {D : Finset V} {u : V} {A : Finset (Fin 7)}

/-- Every actual colouring of the SAME graph has exactly one
missing vertex in D for each colour. -/
def ElementaryCover (H : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ (φ : ProperEdgeColouring H 7) (c : Fin 7), ∃! v, v ∈ D ∧ φ.Missing v c

structure BoundaryTable (H : SimpleGraph V) (D : Finset V) (u : V) (A : Finset (Fin 7)) where
  col : ProperEdgeColouring H 7
  miss : ∀ c, col.Missing u c ↔ c ∉ A

theorem endpoint_away (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D) {z : V} (hz : z ∉ D)
    {a b : Fin 7} (ha : a ∈ A) (hb : b ∉ A)
    (hZ : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z b)) :
    ¬ (T.col.twoColour a b).Reachable z u := by
  classical
  obtain ⟨r,hr,uniq⟩ := hcover T.col a
  have hua : ¬ T.col.Missing u a := fun h => ((T.miss a).1 h) ha
  have hub := (T.miss b).2 hb
  have hru : r ≠ u := fun h => hua (h ▸ hr.2)
  have hrb : ¬ T.col.Missing r b := by
    intro h
    obtain ⟨q,hq,uq⟩ := hcover T.col b
    exact hru ((uq r ⟨hr.1,h⟩).trans (uq u ⟨hu,hub⟩).symm)
  have hlink : (T.col.twoColour a b).Reachable u r := by
    by_contra hn
    let ψ := T.col.kempeSwap a b u
    have hma : ψ.Missing u a := (T.col.missing_kempeSwap a b a u u SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_left]; exact hub)
    have hmr : ψ.Missing r a := (T.col.missing_kempeSwap_of_not_reachable a b a u r hn).2 hr.2
    obtain ⟨q,hq,uq⟩ := hcover ψ a
    exact hru ((uq r ⟨hr.1,hmr⟩).trans (uq u ⟨hu,hma⟩).symm)
  have hez : ∃! w, (T.col.twoColour a b).Adj z w := by
    rcases hZ with h | h
    · exact endpoint_of_missing_present T.col h.1 h.2
    · exact endpoint_of_present_missing T.col h.1 h.2
  have huz : u ≠ z := fun h => hz (h ▸ hu)
  have hrz : r ≠ z := fun h => hz (h ▸ hr.1)
  exact fun h => T.col.three_kempe_ends_separate hru.symm huz hrz
    (endpoint_of_present_missing T.col hua hub)
    (endpoint_of_missing_present T.col hr.2 hrb) hez hlink h.symm

theorem swap_away (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D) {z : V} (hz : z ∉ D)
    {a b : Fin 7} (ha : a ∈ A) (hb : b ∉ A)
    (hZ : (T.col.Missing z a ∧ ¬ T.col.Missing z b) ∨
      (¬ T.col.Missing z a ∧ T.col.Missing z b)) :
    ∃ U : BoundaryTable H D u A,
      (∀ v (e : H.Adj u v), U.col.colour e = T.col.colour e) ∧
      (∀ c, U.col.Missing z c ↔ T.col.Missing z (Equiv.swap a b c)) ∧
      (∀ v (e : H.Adj z v), U.col.colour e = Equiv.swap a b (T.col.colour e)) := by
  have hsep := endpoint_away T hcover hu hz ha hb hZ
  let U : BoundaryTable H D u A :=
    ⟨T.col.kempeSwap a b z,
      fun c => (T.col.missing_kempeSwap_of_not_reachable a b c z u hsep).trans (T.miss c)⟩
  exact ⟨U,fun _ e => T.col.kempeSwap_colour_of_not_reachable a b e hsep,
    fun c => T.col.missing_kempeSwap a b c z z SimpleGraph.Reachable.rfl,
    fun _ e => T.col.kempeSwap_colour_of_reachable a b e SimpleGraph.Reachable.rfl⟩

theorem stem_mem (T : BoundaryTable H D u A) {w : V}
    (e : H.Adj u w) : T.col.colour e ∈ A := by
  classical
  by_contra h
  exact (T.miss _).2 h e rfl

theorem two_edge_obstruction (T : BoundaryTable H D u A)
    (hcover : ElementaryCover H D) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {a b : Fin 7} (he : T.col.colour e = a) (hf : T.col.colour f = b)
    (ha : a ∈ A) (hb : b ∉ A) (hm : T.col.Missing z a) : False := by
  have hsep := endpoint_away T hcover hu hz ha hb (.inl ⟨hm,fun h => h f hf⟩)
  have h1 : (T.col.twoColour a b).Adj u w := ⟨e,.inl he⟩
  have h2 : (T.col.twoColour a b).Adj z w := ⟨f,.inr hf⟩
  exact hsep (h2.reachable.trans h1.reachable.symm)

/-- If the root's second missing palette has two distinct colours,
the stem colour cannot be missing at a remote endpoint. Four complete
cross exchanges suffice; all keep the same actual root table palettes. -/
theorem stem_not_missing (T : BoundaryTable H D u A) (hcover : ElementaryCover H D) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {b₁ b₂ : Fin 7} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ¬ T.col.Missing z (T.col.colour e) := by
  classical
  intro hm
  let c := T.col.colour e
  let g := T.col.colour f
  have hc : c ∈ A := stem_mem T e
  have hgc : g ≠ c := hm f
  have hg : g ∈ A := by
    by_contra hn
    exact two_edge_obstruction T hcover hu hz e f rfl rfl hc hn hm
  have hcb₁ : c ≠ b₁ := fun h => hb₁ (h ▸ hc)
  have hcb₂ : c ≠ b₂ := fun h => hb₂ (h ▸ hc)
  have hgb₁ : g ≠ b₁ := fun h => hb₁ (h ▸ hg)
  have hgb₂ : g ≠ b₂ := fun h => hb₂ (h ▸ hg)
  have allB (b : Fin 7) (hb : b ∉ A) : ¬ T.col.Missing z b := by
    intro h
    obtain ⟨U,hy,hmU,hzU⟩ := swap_away T hcover hu hz hg hb
      (.inr ⟨fun h => h f rfl,h⟩)
    have hfU : U.col.colour f = b := by rw [hzU w f]; exact Equiv.swap_apply_left g b
    have hmc : U.col.Missing z c := (hmU c).2 (by
      rw [Equiv.swap_apply_of_ne_of_ne hgc.symm (show c ≠ b from fun e => hb (e ▸ hc))]
      exact hm)
    exact two_edge_obstruction U hcover hu hz e f (hy w e) hfU hc hb hmc
  have hp₁ := allB b₁ hb₁
  have hp₂ := allB b₂ hb₂
  obtain ⟨U1,hy1,hm1,hz1⟩ := swap_away T hcover hu hz hc hb₁
    (.inl ⟨hm,hp₁⟩)
  have hf1 : U1.col.colour f = g := by
    rw [hz1 w f]
    exact Equiv.swap_apply_of_ne_of_ne hgc hgb₁
  have hmB1 : U1.col.Missing z b₁ := (hm1 b₁).2 (by rw [Equiv.swap_apply_right]; exact hm)
  have hc1 : ¬ U1.col.Missing z c := by
    intro h
    have hh := (hm1 c).1 h
    rw [Equiv.swap_apply_left] at hh
    exact hp₁ hh
  have hp21 : ¬ U1.col.Missing z b₂ := by
    intro h
    have hh := (hm1 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hcb₂.symm hbne.symm] at hh
    exact hp₂ hh
  obtain ⟨U2,hy2,hm2,hz2⟩ := swap_away U1 hcover hu hz hg hb₁
    (.inr ⟨fun h => h f hf1,hmB1⟩)
  have hf2 : U2.col.colour f = b₁ := by rw [hz2 w f,hf1,Equiv.swap_apply_left]
  have hmg2 : U2.col.Missing z g := (hm2 g).2 (by rw [Equiv.swap_apply_left]; exact hmB1)
  have hc2 : ¬ U2.col.Missing z c := by
    intro h
    have hh := (hm2 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₁] at hh
    exact hc1 hh
  have hp22 : ¬ U2.col.Missing z b₂ := by
    intro h
    have hh := (hm2 b₂).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgb₂.symm hbne.symm] at hh
    exact hp21 hh
  obtain ⟨U3,hy3,hm3,hz3⟩ := swap_away U2 hcover hu hz hg hb₂
    (.inl ⟨hmg2,hp22⟩)
  have hf3 : U3.col.colour f = b₁ := by
    rw [hz3 w f,hf2,Equiv.swap_apply_of_ne_of_ne hgb₁.symm hbne]
  have hmB2 : U3.col.Missing z b₂ := (hm3 b₂).2 (by rw [Equiv.swap_apply_right]; exact hmg2)
  have hc3 : ¬ U3.col.Missing z c := by
    intro h
    have hh := (hm3 c).1 h
    rw [Equiv.swap_apply_of_ne_of_ne hgc.symm hcb₂] at hh
    exact hc2 hh
  obtain ⟨U4,hy4,hm4,hz4⟩ := swap_away U3 hcover hu hz hc hb₂
    (.inr ⟨hc3,hmB2⟩)
  have hf4 : U4.col.colour f = b₁ := by
    rw [hz4 w f,hf3,Equiv.swap_apply_of_ne_of_ne hcb₁.symm hbne]
  have hmc4 : U4.col.Missing z c := (hm4 c).2 (by rw [Equiv.swap_apply_left]; exact hmB2)
  exact two_edge_obstruction U4 hcover hu hz e f
    ((hy4 w e).trans ((hy3 w e).trans ((hy2 w e).trans (hy1 w e)))) hf4 hc hb₁ hmc4

/-- With two complementary missing colours at y, every colour is
present at z on the actual path x-y-w-z. -/
theorem tight_path_no_missing (T : BoundaryTable H D u A) (hcover : ElementaryCover H D) (hu : u ∈ D)
    {w z : V} (hz : z ∉ D)
    (e : H.Adj u w) (f : H.Adj z w)
    {b₁ b₂ : Fin 7} (hb₁ : b₁ ∉ A) (hb₂ : b₂ ∉ A) (hbne : b₁ ≠ b₂) :
    ∀ p, ¬ T.col.Missing z p := by
  classical
  intro p hp
  let c := T.col.colour e
  have hc := stem_mem T e
  have force {U : BoundaryTable H D u A} (he : U.col.colour e = c)
      {b : Fin 7} (hb : b ∉ A) (hm : U.col.Missing z b) : False := by
    have hn : ¬ U.col.Missing z c := by
      intro h
      exact stem_not_missing U hcover hu hz e f hb₁ hb₂ hbne (he.symm ▸ h)
    obtain ⟨W,hy,hmW,_⟩ := swap_away U hcover hu hz hc hb
      (.inr ⟨hn,hm⟩)
    have hm' : W.col.Missing z c := (hmW c).2 (by rw [Equiv.swap_apply_left]; exact hm)
    exact stem_not_missing W hcover hu hz e f hb₁ hb₂ hbne
      (((hy w e).trans he).symm ▸ hm')
  by_cases hA : p ∈ A
  · by_cases hm : T.col.Missing z b₁
    · exact force rfl hb₁ hm
    · obtain ⟨U,hy,hmU,_⟩ := swap_away T hcover hu hz hA hb₁
        (.inl ⟨hp,hm⟩)
      have hm' : U.col.Missing z b₁ := (hmU b₁).2 (by rw [Equiv.swap_apply_right]; exact hp)
      exact force (hy w e) hb₁ hm'
  · exact force rfl hA hp

end PaletteBoundary
end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.PaletteBoundary.endpoint_away
#print axioms Main7A2.AuditSpecial.PaletteBoundary.tight_path_no_missing
