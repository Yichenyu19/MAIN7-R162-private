import Main7A2.AuditR109ProtectedRootRouting
open Main7 Finset Main7.ProperEdgeColouring
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
namespace Main7A2.AuditSpecial.ProtectedRouting
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z w : V}

theorem stable_mono {φ ψ : ProperEdgeColouring (FanRoot G x y) 7}
    {A B : Finset (Fin 7)} (h : Stable (z := z) φ ψ A) (hAB : A ⊆ B) :
    Stable (z := z) φ ψ B :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    fun u v e he => h.2.2.2.2.1 u v e (fun hh => he (hAB hh)),
    fun c hc => h.2.2.2.2.2 c (fun hh => hc (hAB hh))⟩

private theorem erase_nonempty {A : Finset (Fin 7)} (ha : 2 ≤ A.card) (t : Fin 7) :
    (A.erase t).Nonempty := by
  classical
  apply card_pos.mp
  by_cases ht : t ∈ A
  · rw [card_erase_of_mem ht]
    omega
  · rw [erase_eq_of_notMem ht]
    omega

/-- Move a vacancy without changing a distinguished physical edge.
The two root deficit palettes each need at least two positions. -/
theorem route_avoiding (hc : SevenCritical G) (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y) {A B : Finset (Fin 7)}
    (hA : ∀ a ∈ A, φ.Missing x a) (hB : ∀ b ∈ B, φ.Missing y b)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (f : (FanRoot G x y).Adj z w)
    {c : Fin 7} (hc' : c ∈ A ∪ B) (hct : c ≠ φ.colour f)
    (hv : ∃ v ∈ A ∪ B, φ.Missing z v) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      Stable (z := z) φ ψ (A ∪ B) ∧ ψ.Missing z c ∧ ψ.colour f = φ.colour f := by
  classical
  let t := φ.colour f
  have hsub : A.erase t ∪ B.erase t ⊆ A ∪ B := by
    intro a hm
    rcases mem_union.mp hm with hm | hm
    · exact mem_union_left _ (mem_erase.mp hm).2
    · exact mem_union_right _ (mem_erase.mp hm).2
  have hmem {a : Fin 7} (h : a ∈ A ∪ B) (hne : a ≠ t) :
      a ∈ A.erase t ∪ B.erase t := by
    rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hne,h⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hne,h⟩)
  obtain ⟨v,hvC,hvz⟩ := hv
  have hvt : v ≠ t := fun he => hvz f he.symm
  obtain ⟨ψ,hs,hcz⟩ := route_vacancy hc e φ hzx hzy
    (A := A.erase t) (B := B.erase t)
    (fun a hm => hA a (mem_erase.mp hm).2)
    (fun b hm => hB b (mem_erase.mp hm).2)
    (erase_nonempty ha t) (erase_nonempty hb t) (hmem hc' hct)
    ⟨v,hmem hvC hvt,hvz⟩
  exact ⟨ψ,stable_mono hs hsub,hcz,hs.2.2.2.2.1 z w f (by simp [t])⟩

/-- Move a chosen actual edge to the opposite root palette. Its
previous colour is now missing at the external vertex. -/
theorem route_cross_token (hc : SevenCritical G) (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y) {A B : Finset (Fin 7)}
    (hA : ∀ a ∈ A, φ.Missing x a) (hB : ∀ b ∈ B, φ.Missing y b)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (f : (FanRoot G x y).Adj z w) {c : Fin 7}
    (hr : (φ.colour f ∈ A ∧ c ∈ B) ∨ (φ.colour f ∈ B ∧ c ∈ A))
    (hv : ∃ v ∈ A ∪ B, φ.Missing z v) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      Stable (z := z) φ ψ (A ∪ B) ∧ ψ.colour f = c ∧ φ.colour f ≠ c ∧
      ψ.Missing z (φ.colour f) := by
  classical
  have ht : φ.colour f ∈ A ∪ B := hr.elim (fun h => mem_union_left _ h.1) (fun h => mem_union_right _ h.1)
  have hc' : c ∈ A ∪ B := hr.elim (fun h => mem_union_right _ h.2) (fun h => mem_union_left _ h.2)
  have hne : φ.colour f ≠ c := by
    intro he
    rcases hr with h | h
    · exact hc.no_seven_colour ⟨φ.restoreEdge c (he ▸ hA _ h.1) (hB _ h.2)⟩
    · exact hc.no_seven_colour ⟨φ.restoreEdge c (hA _ h.2) (he ▸ hB _ h.1)⟩
  obtain ⟨χ,hs,hcz,hf⟩ := route_avoiding hc e φ hzx hzy hA hB ha hb f hc' hne.symm hv
  have hroot : (χ.Missing x (φ.colour f) ∧ χ.Missing y c) ∨
      (χ.Missing y (φ.colour f) ∧ χ.Missing x c) := by
    rcases hr with h | h
    · exact .inl ⟨(hs.1 _).2 (hA _ h.1),(hs.2.1 _).2 (hB _ h.2)⟩
    · exact .inr ⟨(hs.2.1 _).2 (hB _ h.1),(hs.1 _).2 (hA _ h.2)⟩
  obtain ⟨ψ,hs',hm,hcol⟩ := cross hc e χ hzx hzy ht hc' hroot hcz
  refine ⟨ψ,stable_trans hs hs',?_,hne,hm⟩
  rw [hcol w f,hf,Equiv.swap_apply_left]

/-- The terminal normalisation used before protected path reversal:
any selected C-edge at the outside vertex can be put at the prescribed
first-root missing position, and a prescribed second-root position
made vacant, while all root stars and all non-C edges remain fixed. -/
theorem prepare_terminal (hc : SevenCritical G) (e : G.Adj x y)
    (φ : ProperEdgeColouring (FanRoot G x y) 7)
    (hzx : z ≠ x) (hzy : z ≠ y) {A B : Finset (Fin 7)}
    (hA : ∀ a ∈ A, φ.Missing x a) (hB : ∀ b ∈ B, φ.Missing y b)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card)
    (f : (FanRoot G x y).Adj z w) (hf : φ.colour f ∈ A ∪ B)
    {m n : Fin 7} (hm : m ∈ A) (hn : n ∈ B)
    (hv : ∃ v ∈ A ∪ B, φ.Missing z v) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7,
      Stable (z := z) φ ψ (A ∪ B) ∧ ψ.colour f = m ∧ ψ.Missing z n := by
  classical
  have hmn : m ≠ n := by
    intro he
    exact hc.no_seven_colour ⟨φ.restoreEdge n (he ▸ hA _ hm) (hB _ hn)⟩
  have move : ∃ χ : ProperEdgeColouring (FanRoot G x y) 7,
      Stable (z := z) φ χ (A ∪ B) ∧ χ.colour f = m ∧
      (∃ v ∈ A ∪ B, χ.Missing z v) := by
    by_cases he : φ.colour f = m
    · exact ⟨φ,stable_refl φ _,he,hv⟩
    rcases mem_union.mp hf with ht | ht
    · obtain ⟨χ,hs,hf',_,hvac⟩ := route_cross_token hc e φ hzx hzy hA hB ha hb f
        (.inl ⟨ht,hn⟩) hv
      obtain ⟨ψ,hs',hm',_,hvn⟩ := route_cross_token hc e χ hzx hzy
        (fun a ha' => (hs.1 a).2 (hA a ha')) (fun b hb' => (hs.2.1 b).2 (hB b hb'))
        ha hb f (.inr ⟨hf'.symm ▸ hn,hm⟩) ⟨φ.colour f,mem_union_left _ ht,hvac⟩
      exact ⟨ψ,stable_trans hs hs',hm',χ.colour f,mem_union_right _ (hf'.symm ▸ hn),hvn⟩
    · obtain ⟨χ,hs,hf',_,hvac⟩ := route_cross_token hc e φ hzx hzy hA hB ha hb f
        (.inr ⟨ht,hm⟩) hv
      exact ⟨χ,hs,hf',φ.colour f,mem_union_right _ ht,hvac⟩
  obtain ⟨χ,hs,hcol,hvχ⟩ := move
  obtain ⟨ψ,hs',hn',hf'⟩ := route_avoiding hc e χ hzx hzy
    (fun a ha' => (hs.1 a).2 (hA a ha')) (fun b hb' => (hs.2.1 b).2 (hB b hb'))
    ha hb f (mem_union_right A hn) (by rw [hcol]; exact hmn.symm) hvχ
  exact ⟨ψ,stable_trans hs hs',hf'.trans hcol,hn'⟩

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.route_avoiding
#print axioms Main7A2.AuditSpecial.ProtectedRouting.route_cross_token
#print axioms Main7A2.AuditSpecial.ProtectedRouting.prepare_terminal
