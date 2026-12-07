import Main7A2.R28CKiteChargeGateway

open Main7 Main7.ProperEdgeColouring
namespace Main7A2
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
variable {u s t : V} {a b c : Fin k}

/-- Recolouring a physical edge st to a third common vacancy forces
the ORIGINAL two-colour component from u to pass through st. -/
theorem recolour_bridge_link (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k)
    (e : (FanRoot G u s).Adj s t) (he : φ.colour e = b)
    (hua : φ.Missing u a) (hsc : φ.Missing s c) (htc : φ.Missing t c)
    (hca : c ≠ a) (hcb : c ≠ b) :
    (φ.twoColour a b).Reachable u t := by
  classical
  let P := FanRoot G u s
  let Q := FanRoot P s t
  have hQP : Q ≤ P := fun _ _ h => (fanRoot_adj_iff.mp h).1
  let ρ := φ.restrict hQP
  have hsc' : ρ.Missing s c := fun _ h => hsc (hQP h)
  have htc' : ρ.Missing t c := fun _ h => htc (hQP h)
  let ψ := ρ.restoreEdge c hsc' htc'
  have hu : ψ.Missing u a :=
    restoreEdge_missing_other ρ c a hsc' htc' (fun _ h => hua (hQP h)) hca
  have hsb : ρ.Missing s b := by
    rw [← he]
    exact missing_of_restrict_cut φ hQP e (fun h => (fanRoot_adj_iff.mp h).2 rfl)
  have hs : ψ.Missing s b :=
    restoreEdge_missing_other ρ c b hsc' htc' hsb hcb
  have hl := ψ.reachable_missing_of_uncolourable hG a b hu hs
  have hsub : ψ.twoColour a b ≤ φ.twoColour a b := by
    intro v w h
    obtain ⟨f,hf⟩ := h
    by_cases hf' : Q.Adj v w
    · have hcol : ψ.colour f = φ.colour f :=
        ρ.restoreEdge_colour_on_retained c hsc' htc' hf'
      exact ⟨f,hf.imp (hcol.symm.trans) (hcol.symm.trans)⟩
    · have heq : s(v,w) = s(s,t) := by
        by_contra hn
        exact hf' (fanRoot_adj_iff.mpr ⟨f,hn⟩)
      have hcol : ψ.colour f = c := by
        rcases (Sym2.mk_eq_mk_iff (p:=(v,w)) (q:=(s,t))).mp heq with h | h
        · have hv : v = s := congrArg Prod.fst h
          have hw : w = t := congrArg Prod.snd h
          subst v; subst w
          exact ρ.restoreEdge_colour_on_root c hsc' htc' e
        · have hv : v = t := congrArg Prod.fst h
          have hw : w = s := congrArg Prod.snd h
          subst v; subst w
          exact (ψ.symmetric e).symm.trans (ρ.restoreEdge_colour_on_root c hsc' htc' e)
      exact False.elim (hf.elim (fun h => hca (hcol.symm.trans h))
        (fun h => hcb (hcol.symm.trans h)))
  exact (reach_mono_actual hsub hl).trans (show (φ.twoColour a b).Adj s t
    from ⟨e,Or.inr he⟩).reachable

/-- If the remote terminal also misses a, no other missing-a
vertex can lie on this forced bridge component. -/
theorem recolour_bridge_excludes (φ : ProperEdgeColouring (FanRoot G u s) k)
    (hG : ¬ HasKColouring G k) {v : V}
    (e : (FanRoot G u s).Adj s t) (he : φ.colour e = b)
    (hua : φ.Missing u a) (hta : φ.Missing t a)
    (hsc : φ.Missing s c) (htc : φ.Missing t c)
    (hca : c ≠ a) (hcb : c ≠ b)
    (hut : u ≠ t) (huv : u ≠ v) (htv : t ≠ v)
    (hva : φ.Missing v a) :
    ¬ (φ.twoColour a b).Reachable u v :=
  linked_missing_excludes_third φ hut huv htv hua hta hva
    (recolour_bridge_link φ hG e he hua hsc htc hca hcb)

end Main7A2
#print axioms Main7A2.recolour_bridge_link
#print axioms Main7A2.recolour_bridge_excludes
