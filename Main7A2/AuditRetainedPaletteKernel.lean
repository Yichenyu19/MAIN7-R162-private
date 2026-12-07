import Main7A2.AuditFiveFivePaymentClosure
import Main7.PhysicalSlots

open Finset Main7 Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

namespace Main7A2.AuditSpecial
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The retained root host is uncolourable in its own palette size:
a colouring could otherwise be combined with the discarded original
colours, on the same physical graph. -/
theorem retained_root_uncolourable (hc : SevenCritical G)
    {x y : V} (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) (K : Finset (Fin 7)) :
    ¬ HasKColouring (φ.rootedRetention K) K.card := by
  classical
  rintro ⟨ψ⟩
  let H := φ.rootedRetention K
  let p : Fin K.card ≃ {c : Fin 7 // c ∈ K} :=
    (Fintype.equivOfCardEq (by simp : Fintype.card {c : Fin 7 // c ∈ K} =
      Fintype.card (Fin K.card))).symm
  have outside {a b : V} (f : G.Adj a b) (h : ¬ H.Adj a b) :
      ∃ ed : (FanRoot G x y).Adj a b, φ.colour ed ∉ K := by
    have h' : (φ.rootedRetention univ).Adj a b := (φ.rootedRetention_univ e).symm ▸ f
    rcases h' with ⟨ed,_⟩ | hr
    · exact ⟨ed,fun hm => h (.inl ⟨ed,hm⟩)⟩
    · exact (h (.inr hr)).elim
  let col : EdgeColour G 7 := fun {a b} f =>
    if h : H.Adj a b then (p (ψ.colour h)).val
    else φ.colour (outside f h).choose
  apply hc.no_seven_colour
  refine ⟨{colour := col, symmetric := ?_, proper := ?_}⟩
  · intro a b f
    by_cases h : H.Adj a b
    · simpa [col,h,h.symm] using congrArg (fun i => (p i).val) (ψ.symmetric h)
    · have hn : ¬ H.Adj b a := fun hh => h hh.symm
      simpa [col,h,hn] using φ.symmetric (outside f h).choose
  · intro a b d f g hne
    by_cases hf : H.Adj a b <;> by_cases hg : H.Adj a d
    · simp only [col,dif_pos hf,dif_pos hg]
      intro h
      exact ψ.proper hf hg hne (p.injective (Subtype.ext h))
    · simp only [col,dif_pos hf,dif_neg hg]
      intro h
      exact (outside g hg).choose_spec (h ▸ (p (ψ.colour hf)).property)
    · simp only [col,dif_neg hf,dif_pos hg]
      intro h
      exact (outside f hf).choose_spec (h.symm ▸ (p (ψ.colour hg)).property)
    · simpa only [col,dif_neg hf,dif_neg hg] using
        φ.proper (outside f hf).choose (outside g hg).choose hne

/-- The same retained host with its real root removed is colourable
with exactly the retained palette size. -/
theorem retained_root_deleted_colourable
    {x y : V} (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (K : Finset (Fin 7)) :
    HasKColouring (FanRoot (φ.rootedRetention K) x y) K.card := by
  classical
  let p : {c : Fin 7 // c ∈ K} ≃ Fin K.card :=
    Fintype.equivOfCardEq (by simp)
  have hret {a b : V} (h : (FanRoot (φ.rootedRetention K) x y).Adj a b) :
      (φ.retainedGraph K).Adj a b := by
    rcases (SimpleGraph.deleteEdges_adj.mp h).1 with hr | hr
    · exact hr
    · rw [SimpleGraph.adj_edge] at hr
      have he := hr.1
      exact ((SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton_iff.mpr he.symm)).elim
  let col : EdgeColour (FanRoot (φ.rootedRetention K) x y) K.card :=
    fun {_ _} h => p ⟨φ.colour (hret h).choose,(hret h).choose_spec⟩
  refine ⟨{colour := col, symmetric := ?_, proper := ?_}⟩
  · intro a b h
    apply congrArg p
    apply Subtype.ext
    exact φ.symmetric (hret h).choose
  · intro a b d h j hne eq
    exact φ.proper (hret h).choose (hret j).choose hne
      (congrArg Subtype.val (p.injective eq))

end Main7A2.AuditSpecial
#print axioms Main7A2.AuditSpecial.retained_root_uncolourable
#print axioms Main7A2.AuditSpecial.retained_root_deleted_colourable
