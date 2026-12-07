import Main7A2.R28CKitePhysicalStep

open Main7 Main7.ProperEdgeColouring
namespace Main7A2.KiteOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y c u t z : V}
variable (F : Frame G x y c u t z)

theorem Frame.no_goal_left (hG : ¬ HasKColouring G 7)
    {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (hg : F.W.selected T.col = F.L.selected T.col)
    (hh : F.W.other T.col = F.L.other T.col)
    (hfull : ∀ q, ¬ T.col.Missing c q)
    (hgoal : (F.state T).Goal)
    (he : β = T.col.colour F.us) : False := by
  obtain ⟨mb,ma,mc,md,me,_⟩ := hgoal
  have hv := F.state_valid T hg
  have hgL : T.col.colour F.L.e₁.symm = F.L.selected T.col :=
    (T.col.symmetric F.L.e₁).symm
  have hgR : T.col.colour F.W.e₁.symm = F.L.selected T.col :=
    (T.col.symmetric F.W.e₁).symm.trans hg
  have hbγ : T.col.colour F.L.e₁.symm ≠ β := by
    rw [hgL]
    exact mb.1.symm
  have heγ : T.col.colour F.L.e₁.symm ≠ T.col.colour F.ur := by
    rw [hgL]
    exact me.1.symm
  have hae : T.col.colour F.yu ≠ T.col.colour F.ur := hv.2.2.2.2.1
  have hde : T.col.colour F.us ≠ T.col.colour F.ur := hv.2.2.2.2.2.2.2.1
  have heb : T.col.colour F.ur ≠ β := fun h => hde (he.symm.trans h.symm)
  exact beta_normalized_kite_impossible T hG F.distinct F.xy F.xc hfull
    F.yu F.cu F.us F.L.e₁.symm F.ur F.W.e₁.symm he.symm rfl
    (hgR.trans hgL.symm)
    ((F.miss_left T _).1 ma) ((F.miss_left T _).1 mb)
    ((F.miss_right T hg hh _).1 ma) ((F.miss_right T hg hh _).1 mb)
    ((F.miss_right T hg hh _).1 me)
    ((F.miss_left T _).1 mc) ((F.miss_right T hg hh _).1 mc)
    hbγ heγ hae heb

theorem Frame.real_no_goal (hG : ¬ HasKColouring G 7) (S : State)
    (h : F.Real S) : ¬ S.Goal := by
  obtain ⟨β,T,hg,hh,hfull,rfl⟩ := h
  intro hgoal
  rcases hgoal.2.2.2.2.2 with he | he
  · exact F.no_goal_left hG T hg hh hfull hgoal he
  let F' : Frame G x y c u z t :=
    ⟨F.xy,F.xc,F.W,F.L,F.yu,F.cu,F.ur,F.us,by
      have hn := F.distinct
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true] at hn ⊢
      tauto⟩
  have hgoal' : (F'.state T).Goal := by
    have h := hgoal
    simp only [Frame.state,State.Goal,State.miss] at h
    simp only [F',Frame.state,State.Goal,State.miss,hg,hh]
    tauto
  exact F'.no_goal_left hG T hg.symm hh.symm hfull hgoal' he

end Main7A2.KiteOrbit
#print axioms Main7A2.KiteOrbit.Frame.real_no_goal
