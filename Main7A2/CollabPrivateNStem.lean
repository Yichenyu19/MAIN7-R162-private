import Main7A2.AuditR113PrivateTerminalC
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
theorem collab_n_stem_terminal_common (hc : SevenCritical G) (e : G.Adj x s)
    (dx : G.degree x = 5) (ds : G.degree s = 6) (dt : G.degree t = 6)
    (hzx : z ≠ x) (hzs : z ≠ s) (hn : ¬ G.Adj x z)
    (htx : t ≠ x) (htz : t ≠ z) (hts : t ≠ s)
    (hpriv : ¬ G.Adj z t) (hw : Function.Injective w)
    (htw : ∀ i, t ≠ w i) (hqw : ∀ i, q ≠ w i) (htq : t ≠ q)
    (φ : ProperEdgeColouring (FanRoot G x s) 7)
    (l : (FanRoot G x s).Adj x t) (j : (FanRoot G x s).Adj x q)
    (ha : φ.Missing s (φ.colour l))
    (hv : ∃ c, φ.Missing z c ∧ (φ.Missing x c ∨ φ.Missing s c))
    {b : Fin 7} (hbt : φ.Missing t b) :
    b ∈ commonPresent φ := by
  classical
  by_contra hR
  let M := φ.retainedMissing univ x
  let N := φ.retainedMissing univ s
  let C := M ∪ N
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
  have hroot (c : Fin 7) : c ∈ C ↔ φ.Missing x c ∨ φ.Missing s c := by
    simp [C,M,N,retainedMissing]
  have hbC : b ∈ C := by
    apply (hroot b).2
    by_contra hh
    exact hR (mem_filter.mpr ⟨mem_univ _,fun h => hh (.inl h),fun h => hh (.inr h)⟩)
  obtain ⟨δ,hδ,hδC⟩ := hv
  obtain ⟨ψ,hs,haz⟩ := global_route_vacancy hc e φ hzx hzs
    (A := M) (B := N) (fun a h => (mem_filter.mp h).2)
    (fun a h => (mem_filter.mp h).2)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
    ((hroot _).2 (.inr ha)) ⟨δ,(hroot δ).2 hδC,hδ⟩
  obtain ⟨k,hk⟩ := six_missing_singleton e dt htx hts φ
  obtain ⟨c,hc'⟩ := six_missing_singleton e dt htx hts ψ
  have hct : ψ.Missing t c := (mem_filter.mp (show c ∈ ψ.retainedMissing univ t by rw [hc']; simp)).2
  have hcC : c ∈ C := by
    by_contra hnC
    have hcφ := (hs.2.2.2.2.2 t c hnC).1 hct
    have hbEq : b = k := by
      have h : b ∈ φ.retainedMissing univ t := mem_filter.mpr ⟨mem_univ _,hbt⟩
      rw [hk] at h
      exact mem_singleton.mp h
    have hcEq : c = k := by
      have h : c ∈ φ.retainedMissing univ t := mem_filter.mpr ⟨mem_univ _,hcφ⟩
      rw [hk] at h
      exact mem_singleton.mp h
    exact hnC ((hcEq.trans hbEq.symm).symm ▸ hbC)
  have hctC : ψ.Missing x c ∨ ψ.Missing s c :=
    ((hroot c).1 hcC).elim (fun h => .inl ((hs.1 c).2 h)) (fun h => .inr ((hs.2.1 c).2 h))
  have ha' : ψ.Missing s (φ.colour l) := (hs.2.1 _).2 ha
  have hne : φ.colour l ≠ c := by
    intro he
    exact hct l.symm ((ψ.symmetric l.symm).trans ((hs.2.2.1 _ l).trans he))
  exact private_terminal_c w f g hc e dx ds hzx hzs hn htx htz hts hpriv hw htw hqw htq
    ψ l j hct hctC haz (.inr ha') hne

end Main7A2.AuditSpecial.ProtectedRouting
#print axioms Main7A2.AuditSpecial.ProtectedRouting.collab_n_stem_terminal_common
