import Main7A2.R30CPathResult
import Main7A2.R29CForkRealStep

open Main7 Main7.ProperEdgeColouring
namespace Main7A2.ForkOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y u t z : V}
variable (F : Frame G x y u t z)

/-- The left normalized goal produces the verified migrated terminal
obstruction. All terminal vacancies use the same original table. -/
theorem Frame.no_goal_left (hG : ¬ HasKColouring G 7)
    {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (hd : (F.state T).b = (F.state T).d)
    (hp : (F.state T).p = (F.state T).e)
    (mta : (F.state T).mt (F.state T).a)
    (mtq : (F.state T).mt (F.state T).q)
    (mtb : (F.state T).mt (F.state T).b)
    (mza : (F.state T).mz (F.state T).a)
    (mze : (F.state T).mz (F.state T).e)
    (mzb : (F.state T).mz (F.state T).b) : False := by
  let a := T.col.colour F.yu
  let b := F.L.selected T.col
  let c := F.W.selected T.col
  have hn := F.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at hn
  have hv := F.state_valid T
  have had : a ≠ β := hv.1.symm
  have hab : a ≠ b := mta.1
  have hac : a ≠ c := mza.1
  have hbc : b ≠ c := mtq.1.symm
  have hbd : b ≠ β := mtb.1.symm
  have hcd : c ≠ β := mzb.1.symm
  have hf : T.col.colour F.us = β := hd.symm
  have hj : T.col.colour F.ur = b := hp.symm
  have hxu : x ≠ u := by tauto
  have hys : y ≠ F.L.first := by tauto
  obtain ⟨M⟩ := exists_path_result (G:=G) (x:=x) (y:=y) (u:=u)
    (s:=F.L.first) T.col F.xy F.yu F.us hxu hys rfl hf
    ((T.missX a).2 had) ((T.missY β).2 rfl)
  let H := FanRoot G u F.L.first
  have e : H.Adj x y := fanRoot_adj_of_ne F.xy hxu (by tauto)
  have f : H.Adj y u := fanRoot_adj_of_ne (fanRoot_adj_iff.mp F.yu).1 (by tauto) hys
  have g : H.Adj F.L.first t :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp F.L.e₁).1 (by tauto) (by tauto)).symm
  have j : H.Adj u F.W.first :=
    (fanRoot_adj_of_ne (fanRoot_adj_iff.mp F.ur).1.symm (by tauto) (by tauto)).symm
  have l : H.Adj F.W.first z :=
    fanRoot_adj_of_ne (fanRoot_adj_iff.mp F.W.e₁).1.symm (by tauto) (by tauto)
  have hg0 : s(F.L.first,t) ≠ s(y,u) :=
    (fanRoot_adj_iff.mp (fanRoot_adj_of_ne
      (fanRoot_adj_iff.mp F.L.e₁.symm).1 (by tauto : F.L.first ≠ y)
      (by tauto : F.L.first ≠ u) : (FanRoot G y u).Adj F.L.first t)).2
  have hj0 : s(u,F.W.first) ≠ s(y,u) :=
    (fanRoot_adj_iff.mp ((fanRoot_adj_of_ne
      (fanRoot_adj_iff.mp F.ur).1.symm (by tauto : F.W.first ≠ y)
      (by tauto : F.W.first ≠ u) : (FanRoot G y u).Adj F.W.first u).symm)).2
  have hl0 : s(F.W.first,z) ≠ s(y,u) :=
    (fanRoot_adj_iff.mp (fanRoot_adj_of_ne
      (fanRoot_adj_iff.mp F.W.e₁.symm).1 (by tauto : F.W.first ≠ y)
      (by tauto : F.W.first ≠ u) : (FanRoot G y u).Adj F.W.first z)).2
  have hg : M.col.colour g = b :=
    (M.keep_colour F.L.e₁.symm g hg0).trans (T.col.symmetric F.L.e₁).symm
  have hj' : M.col.colour j = b := (M.keep_colour F.ur j hj0).trans hj
  have hl : M.col.colour l = c :=
    (M.keep_colour F.W.e₁.symm l hl0).trans (T.col.symmetric F.W.e₁).symm
  have mt (q : C) (h : T.col.Missing t q) : M.col.Missing t q :=
    M.keep_missing t (by tauto) (by tauto) (by tauto) q h
  have mz (q : C) (h : T.col.Missing z q) : M.col.Missing z q :=
    M.keep_missing z (by tauto) (by tauto) (by tauto) q h
  have hzb : M.col.Missing z b := mz b ((F.missZ T b).1 (by
    change (F.state T).mz (F.state T).p
    rw [hp]
    exact mze))
  exact fork_migrated_impossible M.col hG F.distinct e f g j l
    (M.filled_xy e) (M.filled_yu f) hg hj' hl M.missing_u
    (mt a ((F.missT T a).1 mta)) (mt c ((F.missT T c).1 mtq))
    (M.old_leaf b hab.symm ((T.missX b).2 hbd))
    (M.old_leaf c hac.symm ((T.missX c).2 hcd)) M.missing_s
    (mt β ((F.missT T β).1 mtb))
    (mz a ((F.missZ T a).1 mza)) hzb
    (mz β ((F.missZ T β).1 mzb)) hab hac had hbc hbd hcd

theorem Frame.real_no_goal (hG : ¬ HasKColouring G 7) (S : State)
    (h : F.Real S) : ¬ S.Goal := by
  obtain ⟨β,T,rfl⟩ := h
  intro hgoal
  rcases hgoal with ⟨hd,hp,mta,mtq,mtb,mza,mze,mzb⟩ |
    ⟨he,hq,mza,mzp,mzb,mta,mtd,mtb⟩
  · exact F.no_goal_left hG T hd hp mta mtq mtb mza mze mzb
  let F' : Frame G x y u z t :=
    ⟨F.xy,F.W,F.L,F.yu,F.ur,F.us,by
      have hn := F.distinct
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
        List.nodup_nil,and_true] at hn ⊢
      tauto⟩
  exact F'.no_goal_left hG T he hq mza mzp mzb mta mtd mtb

end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.Frame.real_no_goal
