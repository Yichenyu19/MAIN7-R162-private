import Main7A2.R28CKiteOrbitModel
import Main7.RootedColourShave

open Main7 Main7.ProperEdgeColouring
namespace Main7A2.KiteOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y c u t z : V}

structure Frame (G : SimpleGraph V) (x y c u t z : V) where
  xy : G.Adj x y
  xc : (FanRoot G x y).Adj x c
  L : TerminalLegs (FanRoot G x y) t
  W : TerminalLegs (FanRoot G x y) z
  yu : (FanRoot G x y).Adj y u
  cu : (FanRoot G x y).Adj c u
  us : (FanRoot G x y).Adj u L.first
  ur : (FanRoot G x y).Adj u W.first
  distinct : [x,y,c,u,L.first,t,W.first,z].Nodup

variable (F : Frame G x y c u t z)

def Frame.state {β : C} (T : AuditBetaPath.BetaTable G x y β) : State :=
  ⟨β,T.col.colour F.yu,T.col.colour F.cu,T.col.colour F.us,
    T.col.colour F.ur,F.L.selected T.col,F.L.other T.col⟩

def Frame.Real (S : State) : Prop :=
  ∃ β : C, ∃ T : AuditBetaPath.BetaTable G x y β,
    F.W.selected T.col = F.L.selected T.col ∧
    F.W.other T.col = F.L.other T.col ∧
    (∀ q, ¬ T.col.Missing c q) ∧ S = F.state T

theorem Frame.colour_xc {β : C} (T : AuditBetaPath.BetaTable G x y β) :
    T.col.colour F.xc = β := by
  by_contra h
  exact ((T.missX _).2 h) F.xc rfl

private theorem oriented_colour_ne {H : SimpleGraph V} (φ : ProperEdgeColouring H 7)
    {v w q : V} (e : H.Adj v w) (f : H.Adj v q) (h : w ≠ q) :
    φ.colour e ≠ φ.colour f := φ.proper e f h

theorem Frame.state_valid {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (hg : F.W.selected T.col = F.L.selected T.col) : (F.state T).Valid := by
  have nd := F.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  unfold State.Valid Frame.state
  dsimp only
  have hb1 : β ≠ T.col.colour F.yu := ((T.missY β).2 rfl F.yu).symm
  have hb2 : β ≠ T.col.colour F.cu := by
    intro h
    exact T.col.proper F.xc.symm F.cu (by tauto)
      ((T.col.symmetric F.xc).symm.trans ((F.colour_xc T).trans h))
  have h12 : T.col.colour F.yu ≠ T.col.colour F.cu := by
    rw [T.col.symmetric F.yu,T.col.symmetric F.cu]
    exact T.col.proper F.yu.symm F.cu.symm (by tauto)
  have h13 : T.col.colour F.yu ≠ T.col.colour F.us := by
    rw [T.col.symmetric F.yu]
    exact T.col.proper F.yu.symm F.us (by tauto)
  have h14 : T.col.colour F.yu ≠ T.col.colour F.ur := by
    rw [T.col.symmetric F.yu]
    exact T.col.proper F.yu.symm F.ur (by tauto)
  have h23 : T.col.colour F.cu ≠ T.col.colour F.us := by
    rw [T.col.symmetric F.cu]
    exact T.col.proper F.cu.symm F.us (by tauto)
  have h24 : T.col.colour F.cu ≠ T.col.colour F.ur := by
    rw [T.col.symmetric F.cu]
    exact T.col.proper F.cu.symm F.ur (by tauto)
  have h34 : T.col.colour F.us ≠ T.col.colour F.ur :=
    T.col.proper F.us F.ur (by tauto)
  have h3g : T.col.colour F.us ≠ F.L.selected T.col := by
    unfold TerminalLegs.selected
    rw [T.col.symmetric F.us,T.col.symmetric F.L.e₁]
    exact T.col.proper F.us.symm F.L.e₁.symm (by tauto)
  have h4g : T.col.colour F.ur ≠ F.L.selected T.col := by
    rw [← hg]
    unfold TerminalLegs.selected
    rw [T.col.symmetric F.ur,T.col.symmetric F.W.e₁]
    exact T.col.proper F.ur.symm F.W.e₁.symm (by tauto)
  exact ⟨hb1,hb2,h12,h13,h14,h23,h24,h34,h3g,h4g,F.L.selected_ne_other T.col⟩

theorem Frame.miss_left {β : C} (T : AuditBetaPath.BetaTable G x y β) (q : C) :
    (F.state T).miss q ↔ T.col.Missing t q := by
  rw [F.L.missing_iff]
  simp only [Frame.state,State.miss]
  exact and_congr (ne_comm) (ne_comm)

theorem Frame.miss_right {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (hg : F.W.selected T.col = F.L.selected T.col)
    (hh : F.W.other T.col = F.L.other T.col) (q : C) :
    (F.state T).miss q ↔ T.col.Missing z q := by
  rw [F.W.missing_iff,hg,hh]
  simp only [Frame.state,State.miss]
  exact and_congr (ne_comm) (ne_comm)

theorem Frame.real_valid (S : State) (h : F.Real S) : S.Valid := by
  obtain ⟨β,T,hg,hh,hfull,rfl⟩ := h
  exact F.state_valid T hg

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
  obtain ⟨β,T,hg,hh,hfull,rfl⟩ := h
  let ψ := T.col.relabelColouring p
  let U : AuditBetaPath.BetaTable G x y (p β) :=
    ⟨ψ,fun q => (relabel_missing T.col p x q).trans ((T.missX _).trans
      (by simp only [ne_eq,Equiv.symm_apply_eq])),
      fun q => (relabel_missing T.col p y q).trans ((T.missY _).trans
        (by simp only [Equiv.symm_apply_eq]))⟩
  refine ⟨p β,U,?_,?_,?_,rfl⟩
  · exact congrArg p hg
  · exact congrArg p hh
  · intro q hm
    exact hfull (p.symm q) ((relabel_missing T.col p c q).1 hm)

end Main7A2.KiteOrbit
#print axioms Main7A2.KiteOrbit.Frame.real_valid
#print axioms Main7A2.KiteOrbit.Frame.real_rename
