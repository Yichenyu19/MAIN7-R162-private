import Main7A2.AuditR113GlobalRouting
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

/-- An actual private prefix can be transported through any
root-star-preserving recolouring which fixes the common palette.
Its intermediate and terminal heads necessarily belong to R. -/
theorem transport_private_prefix (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (hw : Function.Injective w)
    (φ ψ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {D : Finset (Fin 7)} (hD : ∀ c ∈ D, c ∉ commonPresent φ)
    (hstable : GlobalStable φ ψ D)
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c))
    {a : Fin 7} (ha : φ.Missing s a)
    (h : PrivatePrefix w f g φ l a) :
    PrivatePrefix w f g ψ l a := by
  have hnot : a ∉ commonPresent φ := fun hm => (mem_filter.mp hm).2.2 ha
  have fix (i : Fin 2) (hi : φ.colour (g i) ∈ commonPresent φ) :
      ψ.colour (g i) = φ.colour (g i) :=
    hstable.2.2.2.2.1 _ _ _ (fun hm => hD _ hm hi)
  rcases h with h | h | h
  · exact .inl ((hstable.2.2.1 _ l).trans h)
  · obtain ⟨i,hi,hend⟩ := h
    have htail : φ.colour (f i) ∉ commonPresent φ := by rw [hi]; exact hnot
    have hR : φ.colour (g i) ∈ commonPresent φ := by
      by_contra hh
      exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i i htail hh (.inl rfl)
    exact .inr (.inl ⟨i,(hstable.2.2.1 _ _).trans hi,
      (fix i hR).trans (hend.trans (hstable.2.2.1 _ l).symm)⟩)
  · obtain ⟨i,j,hij,hi,hlink,hend⟩ := h
    have htail : φ.colour (f i) ∉ commonPresent φ := by rw [hi]; exact hnot
    have hR : φ.colour (g i) ∈ commonPresent φ := by
      by_contra hh
      exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i i htail hh (.inl rfl)
    have hR' : φ.colour (g j) ∈ commonPresent φ := by
      by_contra hh
      exact no_exit_two w f g hc e dx ds hzx hzs hn hw φ hv i j htail hh
        (.inr ⟨hR,hlink⟩)
    exact .inr (.inr ⟨i,j,hij,(hstable.2.2.1 _ _).trans hi,
      (fix i hR).trans (hlink.trans (hstable.2.2.1 _ _).symm),
      (fix j hR').trans (hend.trans (hstable.2.2.1 _ l).symm)⟩)

include f g in
/-- A private terminal cannot miss a five-root missing colour m
if the exterior owner has a different vacancy in the root palette. -/
theorem private_terminal_m (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    {m δ : Fin 7} (hm : φ.Missing x m) (hmt : φ.Missing t m)
    (hδ : φ.Missing z δ) (hδC : φ.Missing x δ ∨ φ.Missing s δ)
    (hδm : δ ≠ m) : False := by
  classical
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  let A := M.erase m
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
  have hmM : m ∈ M := mem_filter.mpr ⟨mem_univ _,hm⟩
  have hmN : m ∉ N := fun h => hc.no_seven_colour ⟨φ.restoreEdge m hm (mem_filter.mp h).2⟩
  have hAc : A.card = 2 := by
    dsimp [A]
    rw [card_erase_of_mem hmM,hMc]
  have hAm : m ∉ A ∪ N := by simp [A,hmN]
  have hA : ∀ c ∈ A, φ.Missing x c := fun c h => (mem_filter.mp (mem_erase.mp h).2).2
  have hN : ∀ c ∈ N, φ.Missing s c := fun c h => (mem_filter.mp h).2
  have hD : ∀ c ∈ A ∪ N, c ∉ commonPresent φ := by
    intro c hc' hr
    rcases mem_union.mp hc' with h | h
    · exact (mem_filter.mp hr).2.1 (hA c h)
    · exact (mem_filter.mp hr).2.2 (hN c h)
  have hδD : δ ∈ A ∪ N := by
    rcases hδC with h | h
    · exact mem_union_left _ (mem_erase.mpr ⟨hδm,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c) := ⟨δ,hδ,hδC⟩
  obtain ⟨a,ha,hp⟩ := actual_private_prefix w f g hc e dx ds hzx hzs hn hw htw hqw htq φ l j hv
  have haD : a ∈ A ∪ N := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha⟩)
  obtain ⟨ψ,hs,haz⟩ := global_route_vacancy hc e φ hzx hzs hA hN
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) haD ⟨δ,hδD,hδ⟩
  have hp' := transport_private_prefix w f g hc e dx ds hzx hzs hn hw φ ψ l hD hs hv ha hp
  exact private_prefix_impossible w f g hc e hzx hzs hn htx htz hts hpriv htw hw ψ l
    ((hs.1 m).2 hm) ((hs.2.1 a).2 ha) haz ((hs.2.2.2.2.2 t m hAm).2 hmt) hp'

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.transport_private_prefix
#print axioms Main7A2.AuditSpecial.ProtectedRouting.private_terminal_m
