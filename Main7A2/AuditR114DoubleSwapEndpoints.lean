import Main7A2.AuditR114DoubleTerminal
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

/-- If the exchange reaches the five-root but not the private
terminal, a common-palette label is transferred into its deficit
palette. The actual prefix is transported by the same transposition
at both central vertices. -/
theorem double_swap_reaches_x (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {a m r : Fin 7} (ha : φ.Missing s a) (haz : φ.Missing z a)
    (hm : φ.Missing x m) (hr : r ∈ commonPresent φ)
    (hrt : φ.Missing t r)
    (hp : PrivatePrefix w f g φ l a)
    (hx : (φ.twoColour r m).Reachable z x)
    (ht : ¬ (φ.twoColour r m).Reachable z t) : False := by
  classical
  have har : a ≠ r := fun he => (mem_filter.mp hr).2.2 (he ▸ ha)
  have ham : a ≠ m := fun he => hc.no_seven_colour ⟨φ.restoreEdge a (he.symm ▸ hm) ha⟩
  let ψ := φ.kempeSwap r m z
  have hmx : ψ.Missing x r :=
    (φ.missing_kempeSwap r m r z x hx).2 (by simpa only [Equiv.swap_apply_left] using hm)
  have hmt : ψ.Missing t r := (φ.missing_kempeSwap_of_not_reachable r m r z t ht).2 hrt
  have hza : ψ.Missing z a :=
    (φ.missing_kempeSwap r m a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne har ham]; exact haz)
  have hsa : ψ.Missing s a := by
    by_cases hs : (φ.twoColour r m).Reachable z s
    · exact (φ.missing_kempeSwap r m a z s hs).2
        (by rw [Equiv.swap_apply_of_ne_of_ne har ham]; exact ha)
    · exact (φ.missing_kempeSwap_of_not_reachable r m a z s hs).2 ha
  have hF (i : Fin 2) : ψ.colour (f i) = Equiv.swap r m (φ.colour (f i)) :=
    φ.kempeSwap_colour_of_reachable r m (f i) hx
  have hG (i : Fin 2) : ψ.colour (g i) = Equiv.swap r m (φ.colour (g i)) :=
    φ.kempeSwap_colour_of_reachable r m (g i) SimpleGraph.Reachable.rfl
  have hL : ψ.colour l = Equiv.swap r m (φ.colour l) :=
    φ.kempeSwap_colour_of_reachable r m l hx
  have hpre : PrivatePrefix w f g ψ l a := by
    rcases hp with h | h | h
    · exact .inl (by rw [hL,h,Equiv.swap_apply_of_ne_of_ne har ham])
    · obtain ⟨i,hi,hj⟩ := h
      exact .inr (.inl ⟨i,by rw [hF,hi,Equiv.swap_apply_of_ne_of_ne har ham],by rw [hG,hL,hj]⟩)
    · obtain ⟨i,j,hij,hi,hijc,hj⟩ := h
      exact .inr (.inr ⟨i,j,hij,by rw [hF,hi,Equiv.swap_apply_of_ne_of_ne har ham],
        by rw [hG,hF,hijc],by rw [hG,hL,hj]⟩)
  exact private_prefix_impossible w f g hc e hzx hzs hn htx htz hts hpriv htw hw ψ l hmx hsa hza hmt hpre

/-- If the exchange reaches the terminal but not x, it gives the
terminal an M-vacancy. A prefix whose head is r can be truncated
to a successful short exit; otherwise the prefix survives. -/
theorem double_swap_reaches_t (hc : SevenCritical G) (e : G.Adj x s)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t)
    {a m r : Fin 7} (ha : φ.Missing s a) (haz : φ.Missing z a)
    (hm : φ.Missing x m) (hmz : φ.Missing z m)
    (hr : r ∈ commonPresent φ) (hrt : φ.Missing t r)
    (hp : PrivatePrefix w f g φ l a)
    (hx : ¬ (φ.twoColour r m).Reachable z x)
    (ht : (φ.twoColour r m).Reachable z t) : False := by
  classical
  have har : a ≠ r := fun he => (mem_filter.mp hr).2.2 (he ▸ ha)
  have ham : a ≠ m := fun he => hc.no_seven_colour ⟨φ.restoreEdge a (he.symm ▸ hm) ha⟩
  let ψ := φ.kempeSwap r m z
  have hmx : ψ.Missing x m := (φ.missing_kempeSwap_of_not_reachable r m m z x hx).2 hm
  have hmt : ψ.Missing t m :=
    (φ.missing_kempeSwap r m m z t ht).2 (by simpa only [Equiv.swap_apply_right] using hrt)
  have hza : ψ.Missing z a :=
    (φ.missing_kempeSwap r m a z z SimpleGraph.Reachable.rfl).2
      (by rw [Equiv.swap_apply_of_ne_of_ne har ham]; exact haz)
  have hsa : ψ.Missing s a := by
    by_cases hs : (φ.twoColour r m).Reachable z s
    · exact (φ.missing_kempeSwap r m a z s hs).2
        (by rw [Equiv.swap_apply_of_ne_of_ne har ham]; exact ha)
    · exact (φ.missing_kempeSwap_of_not_reachable r m a z s hs).2 ha
  have hF (i : Fin 2) : ψ.colour (f i) = φ.colour (f i) :=
    φ.kempeSwap_colour_of_not_reachable r m (f i) hx
  have hL : ψ.colour l = φ.colour l := φ.kempeSwap_colour_of_not_reachable r m l hx
  have hG (i : Fin 2) : ψ.colour (g i) = Equiv.swap r m (φ.colour (g i)) :=
    φ.kempeSwap_colour_of_reachable r m (g i) SimpleGraph.Reachable.rfl
  have fix (i : Fin 2) (hi : φ.colour (g i) ≠ r) : ψ.colour (g i) = φ.colour (g i) := by
    rw [hG,Equiv.swap_apply_of_ne_of_ne hi (fun he => hmz (g i) he)]
  have exit (i : Fin 2) (hi : φ.colour (g i) = r) : ψ.Missing x (ψ.colour (g i)) := by
    rw [hG,hi,Equiv.swap_apply_left]
    exact hmx
  have ender (h : PrivatePrefix w f g ψ l a) : False :=
    private_prefix_impossible w f g hc e hzx hzs hn htx htz hts hpriv htw hw ψ l hmx hsa hza hmt h
  rcases hp with h | h | h
  · exact ender (.inl (hL.trans h))
  · obtain ⟨i,hi,hj⟩ := h
    have hia := (hF i).trans hi
    by_cases hir : φ.colour (g i) = r
    · exact ready_n_impossible w f g hc e hzx hzs hn hw ψ
        (.inl ⟨i,hia.symm ▸ hsa,hia.symm ▸ hza,exit i hir⟩)
    · exact ender (.inr (.inl ⟨i,hia,(fix i hir).trans (hj.trans hL.symm)⟩))
  · obtain ⟨i,j,hij,hi,hijc,hj⟩ := h
    have hia := (hF i).trans hi
    by_cases hir : φ.colour (g i) = r
    · exact ready_n_impossible w f g hc e hzx hzs hn hw ψ
        (.inl ⟨i,hia.symm ▸ hsa,hia.symm ▸ hza,exit i hir⟩)
    · have hlink := (fix i hir).trans (hijc.trans (hF j).symm)
      by_cases hjr : φ.colour (g j) = r
      · exact ready_n_impossible w f g hc e hzx hzs hn hw ψ
          (.inr (.inl ⟨i,j,hij,hia.symm ▸ hsa,hia.symm ▸ hza,hlink,exit j hjr⟩))
      · exact ender (.inr (.inr ⟨i,j,hij,hia,hlink,(fix j hjr).trans (hj.trans hL.symm)⟩))

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_swap_reaches_x
#print axioms Main7A2.AuditSpecial.ProtectedRouting.double_swap_reaches_t
