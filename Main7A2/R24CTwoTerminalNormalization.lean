import Main7A2.R24CProtectedRootNormalization
import Main7A2.BetaRootPhysical

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {x y u v : V}

/-- In the degree-two fork/kite domain, both nonroot terminal stars can
stay fixed while a common absent colour becomes the full root's missing
colour. Thus both cross and equal-set violations survive normalization. -/
theorem two_terminal_root_normalization (hc : SevenCritical G)
    (hx : G.degree x = 2) (hy : G.degree y = 7) (hxy : G.Adj x y)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y)
    (U : TerminalLegs (FanRoot G x y) u)
    (W : TerminalLegs (FanRoot G x y) v)
    (φ : ProperEdgeColouring (FanRoot G x y) 7) :
    ∃ ψ : ProperEdgeColouring (FanRoot G x y) 7, ∃ a : Fin 7,
      ψ.Missing y a ∧ ψ.Missing u a ∧ ψ.Missing v a ∧
      (∀ c, ψ.Missing u c ↔ φ.Missing u c) ∧
      (∀ c, ψ.Missing v c ↔ φ.Missing v c) ∧
      U.selected ψ = U.selected φ ∧ U.other ψ = U.other φ ∧
      W.selected ψ = W.selected φ ∧ W.other ψ = W.other φ := by
  classical
  obtain ⟨β,T,hT⟩ := betaTable_of_root_degrees hc.no_seven_colour
    (legsOfTwo G hx hxy) hy φ
  have hxβ : ∀ c, φ.Missing x c ↔ c ≠ β := by rw [← hT]; exact T.missX
  have hyβ : φ.Missing y β := by rw [← hT]; exact (T.missY β).2 rfl
  let A : Finset (Fin 7) := ({β} ∪ {U.selected φ,U.other φ}) ∪
    {W.selected φ,W.other φ}
  have h1 := card_union_le ({β} : Finset (Fin 7)) {U.selected φ,U.other φ}
  have h2 := card_union_le (({β} : Finset (Fin 7)) ∪ {U.selected φ,U.other φ})
    {W.selected φ,W.other φ}
  have hcard : A.card < (univ : Finset (Fin 7)).card := by
    rw [card_singleton,card_pair (U.selected_ne_other φ)] at h1
    rw [card_pair (W.selected_ne_other φ)] at h2
    have h2' : A.card ≤ (({β} : Finset (Fin 7)) ∪ {U.selected φ,U.other φ}).card + 2 := h2
    simp only [card_univ,Fintype.card_fin]
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hmiss : a ≠ β ∧ (U.selected φ ≠ a ∧ U.other φ ≠ a) ∧
      (W.selected φ ≠ a ∧ W.other φ ≠ a) := by
    simp [A] at ha
    grind
  have hua := (U.missing_iff φ a).2 hmiss.2.1
  have hva := (W.missing_iff φ a).2 hmiss.2.2
  obtain ⟨ψ,hψ,hm,he⟩ := promote_missing_preserve_stars hc.no_seven_colour
    hxy φ ((hxβ a).2 hmiss.1) hyβ ({u,v} : Set V) (by
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact ⟨hux,huy,hua⟩
      · exact ⟨hvx,hvy,hva⟩)
  have hu : u ∈ ({u,v} : Set V) := by simp
  have hv : v ∈ ({u,v} : Set V) := by simp
  exact ⟨ψ,a,hψ,(hm u hu a).2 hua,(hm v hv a).2 hva,
    hm u hu,hm v hv,he u hu U.first U.e₁,he u hu U.second U.e₂,
    he v hv W.first W.e₁,he v hv W.second W.e₂⟩

end Main7A2
#print axioms Main7A2.two_terminal_root_normalization
