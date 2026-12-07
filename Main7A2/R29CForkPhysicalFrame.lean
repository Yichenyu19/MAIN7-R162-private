import Main7A2.R29CBetaArbitrarySwap
import Main7.RootedColourShave

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2.ForkOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y u t z : V}

structure Frame (G : SimpleGraph V) (x y u t z : V) where
  xy : G.Adj x y
  L : TerminalLegs (FanRoot G x y) t
  W : TerminalLegs (FanRoot G x y) z
  yu : (FanRoot G x y).Adj y u
  us : (FanRoot G x y).Adj u L.first
  ur : (FanRoot G x y).Adj u W.first
  distinct : [x,y,u,L.first,t,W.first,z].Nodup

variable (F : Frame G x y u t z)

def Frame.vertex (i : I) : V :=
  ![x,y,u,F.L.first,t,F.W.first,z] i

theorem Frame.vertex_injective : Function.Injective F.vertex := by
  have hn := F.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hn
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [Frame.vertex] at h ⊢ <;> tauto

def Frame.state {β : C} (T : AuditBetaPath.BetaTable G x y β) : State :=
  ⟨β,T.col.colour F.yu,T.col.colour F.us,T.col.colour F.ur,
    F.L.selected T.col,F.W.selected T.col,F.L.other T.col,F.W.other T.col⟩

def Frame.Real (S : State) : Prop :=
  ∃ β : C, ∃ T : AuditBetaPath.BetaTable G x y β, S = F.state T

theorem Frame.state_valid {β : C} (T : AuditBetaPath.BetaTable G x y β) :
    (F.state T).Valid := by
  have hn := F.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hn
  unfold State.Valid Frame.state
  dsimp only
  have hb1 : β ≠ T.col.colour F.yu := ((T.missY β).2 rfl F.yu).symm
  have h12 : T.col.colour F.yu ≠ T.col.colour F.us := by
    rw [T.col.symmetric F.yu]
    exact T.col.proper F.yu.symm F.us (by tauto)
  have h13 : T.col.colour F.yu ≠ T.col.colour F.ur := by
    rw [T.col.symmetric F.yu]
    exact T.col.proper F.yu.symm F.ur (by tauto)
  have h23 : T.col.colour F.us ≠ T.col.colour F.ur := T.col.proper F.us F.ur (by tauto)
  have h2p : T.col.colour F.us ≠ F.L.selected T.col := by
    unfold TerminalLegs.selected
    rw [T.col.symmetric F.us,T.col.symmetric F.L.e₁]
    exact T.col.proper F.us.symm F.L.e₁.symm (by tauto)
  have h3q : T.col.colour F.ur ≠ F.W.selected T.col := by
    unfold TerminalLegs.selected
    rw [T.col.symmetric F.ur,T.col.symmetric F.W.e₁]
    exact T.col.proper F.ur.symm F.W.e₁.symm (by tauto)
  exact ⟨hb1,h12,h13,h23,h2p,h3q,F.L.selected_ne_other T.col,F.W.selected_ne_other T.col⟩

theorem Frame.real_valid (S : State) (h : F.Real S) : S.Valid := by
  obtain ⟨β,T,rfl⟩ := h
  exact F.state_valid T

theorem Frame.missT {β : C} (T : AuditBetaPath.BetaTable G x y β) (c : C) :
    (F.state T).mt c ↔ T.col.Missing t c := by
  rw [F.L.missing_iff]
  exact and_congr ne_comm ne_comm

theorem Frame.missZ {β : C} (T : AuditBetaPath.BetaTable G x y β) (c : C) :
    (F.state T).mz c ↔ T.col.Missing z c := by
  rw [F.W.missing_iff]
  exact and_congr ne_comm ne_comm

theorem Frame.missing_exact {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (i : I) (q : C) (hi : known i) :
    (F.state T).missing i q ↔ T.col.Missing (F.vertex i) q := by
  rcases hi with rfl | rfl | rfl | rfl
  · simpa [State.missing,Frame.state,Frame.vertex] using (T.missX q).symm
  · simpa [State.missing,Frame.state,Frame.vertex] using (T.missY q).symm
  · simpa [State.missing,Frame.vertex] using F.missT T q
  · simpa [State.missing,Frame.vertex] using F.missZ T q

private theorem relabel_missing {H : SimpleGraph V} (φ : ProperEdgeColouring H 7)
    (p : Equiv.Perm C) (v : V) (q : C) :
    (φ.relabelColouring p).Missing v q ↔ φ.Missing v (p.symm q) := by
  constructor
  · intro hm w e he
    exact hm e (by change p (φ.colour e) = q; rw [he,p.apply_symm_apply])
  · intro hm w e he
    apply hm e
    apply p.injective
    change p (φ.colour e) = p (p.symm q)
    rw [p.apply_symm_apply]
    exact he

theorem Frame.real_rename (S : State) (h : F.Real S) (p : Equiv.Perm C) :
    F.Real (S.rename p) := by
  obtain ⟨β,T,rfl⟩ := h
  let ψ := T.col.relabelColouring p
  let U : AuditBetaPath.BetaTable G x y (p β) :=
    ⟨ψ,fun q => (relabel_missing T.col p x q).trans ((T.missX _).trans
      (by simp only [ne_eq,Equiv.symm_apply_eq])),
      fun q => (relabel_missing T.col p y q).trans ((T.missY _).trans
        (by simp only [Equiv.symm_apply_eq]))⟩
  exact ⟨p β,U,rfl⟩

end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.Frame.real_valid
#print axioms Main7A2.ForkOrbit.Frame.real_rename
#print axioms Main7A2.ForkOrbit.Frame.missing_exact
#print axioms Main7A2.ForkOrbit.Frame.vertex_injective
