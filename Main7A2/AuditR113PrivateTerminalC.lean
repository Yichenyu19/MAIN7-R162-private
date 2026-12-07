import Main7A2.AuditR113PrivateTerminal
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

include f g in
/-- Private terminal rule for the entire root deficit palette.
If the terminal has a C-vacancy e, the exterior owner cannot
have another C-vacancy distinct from e. -/
theorem private_terminal_c (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    {b δ : Fin 7} (hbt : φ.Missing t b)
    (hbC : φ.Missing x b ∨ φ.Missing s b)
    (hδ : φ.Missing z δ) (hδC : φ.Missing x δ ∨ φ.Missing s δ)
    (hδb : δ ≠ b) : False := by
  classical
  rcases hbC with hbM | hbN
  · exact private_terminal_m w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq φ l j hbM hbt hδ hδC hδb
  · let M := φ.retainedMissing univ x
    have hMc : M.card = 3 := by
      have h := φ.degree_add_fanMissing e x
      simp only [dx,true_or,ite_true] at h
      change 5 + M.card = 7+1 at h
      omega
    obtain ⟨m,hm,hmδ⟩ := exists_mem_notMem_of_card_lt_card
      (show ({δ}:Finset (Fin 7)).card < M.card by simp; omega)
    have hm' := (mem_filter.mp hm).2
    have hmδ' : m ≠ δ := fun h => hmδ (by simp [h])
    let D : Finset (Fin 7) := {m,b}
    have hδD : δ ∉ D := by simp [D,hmδ'.symm,hδb]
    obtain ⟨ψ,hs,hmt,_⟩ := global_cross hc e φ htx hts
      (A := D) (a := m) (b := b) (by simp [D]) (by simp [D])
      (.inl ⟨hm',hbN⟩) hbt
    have hδ' : ψ.Missing z δ := (hs.2.2.2.2.2 z δ hδD).2 hδ
    have hδC' : ψ.Missing x δ ∨ ψ.Missing s δ :=
      hδC.elim (fun h => .inl ((hs.1 δ).2 h)) (fun h => .inr ((hs.2.1 δ).2 h))
    exact private_terminal_m w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq ψ l j
      ((hs.1 m).2 hm') hmt hδ' hδC' hmδ'.symm

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.private_terminal_c
