import Main7A2.R28CKitePhysicalFrame

open Main7 Main7.ProperEdgeColouring
namespace Main7A2.KiteOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
variable {x y c u t z : V}
variable (F : Frame G x y c u t z)

theorem Frame.real_step (hG : ¬ HasKColouring G 7)
    (S : State) (h : F.Real S) (q : C) (hq : S.eligible q) :
    ∃ m : Bool, S.Allowed q true m ∧ F.Real (S.next q true m) := by
  classical
  obtain ⟨β,T,hg,hh,hfull,rfl⟩ := h
  have nd := F.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  have ha : q ≠ β := hq.1
  have ht : T.col.Missing t q ∨ T.col.Missing t β :=
    hq.2.imp (fun h => (F.miss_left T q).1 h) (fun h => (F.miss_left T β).1 h)
  have hz : T.col.Missing z q ∨ T.col.Missing z β :=
    hq.2.imp (fun h => (F.miss_right T hg hh q).1 h)
      (fun h => (F.miss_right T hg hh β).1 h)
  have htx : t ≠ x := by tauto
  have hty : t ≠ y := by tauto
  have hzx : z ≠ x := by tauto
  have hzy : z ≠ y := by tauto
  let H := T.col.twoColour q β
  have hnT : ¬ H.Reachable y t :=
    beta_root_chain_avoids T hG F.xy.ne ha htx hty ht
  have hnZ : ¬ H.Reachable y z :=
    beta_root_chain_avoids T hG F.xy.ne ha hzx hzy hz
  have hcx : H.Adj x c := ⟨F.xc,Or.inr (F.colour_xc T)⟩
  have hc : H.Reachable y c := (AuditBetaPath.root_link T hG ha).symm.trans hcx.reachable
  let m : Bool := if H.Reachable y u then true else false
  have hm : m = true ↔ H.Reachable y u := by simp [m]
  let U := beta_root_swap T hG ha
  have leftEq : F.L.selected U.col = F.L.selected T.col :=
    beta_root_swap_edge_away T hG F.xy.ne ha htx hty ht F.L.e₁
  have leftOther : F.L.other U.col = F.L.other T.col :=
    beta_root_swap_edge_away T hG F.xy.ne ha htx hty ht F.L.e₂
  have rightEq : F.W.selected U.col = F.W.selected T.col :=
    beta_root_swap_edge_away T hG F.xy.ne ha hzx hzy hz F.W.e₁
  have rightOther : F.W.other U.col = F.W.other T.col :=
    beta_root_swap_edge_away T hG F.xy.ne ha hzx hzy hz F.W.e₂
  have armL : U.col.colour F.us =
      if m then Equiv.swap q β (T.col.colour F.us) else T.col.colour F.us := by
    change (T.col.kempeSwap q β y).colour F.us = _
    by_cases hr : H.Reachable y u
    · rw [T.col.kempeSwap_colour_of_reachable q β F.us hr,if_pos (hm.2 hr)]
    · have hm' : m = false := by simp [m,hr]
      rw [T.col.kempeSwap_colour_of_not_reachable q β F.us hr,if_neg (by simp [hm'])]
  have armR : U.col.colour F.ur =
      if m then Equiv.swap q β (T.col.colour F.ur) else T.col.colour F.ur := by
    change (T.col.kempeSwap q β y).colour F.ur = _
    by_cases hr : H.Reachable y u
    · rw [T.col.kempeSwap_colour_of_reachable q β F.ur hr,if_pos (hm.2 hr)]
    · have hm' : m = false := by simp [m,hr]
      rw [T.col.kempeSwap_colour_of_not_reachable q β F.ur hr,if_neg (by simp [hm'])]
  have parentL : U.col.colour F.yu = Equiv.swap q β (T.col.colour F.yu) :=
    T.col.kempeSwap_colour_of_reachable q β F.yu SimpleGraph.Reachable.rfl
  have parentR : U.col.colour F.cu = Equiv.swap q β (T.col.colour F.cu) :=
    T.col.kempeSwap_colour_of_reachable q β F.cu hc
  have hstate : F.state U = (F.state T).next q true m := by
    simp only [Frame.state,State.next,Bool.true_eq,if_true]
    rw [parentL,parentR,armL,armR,leftEq,leftOther]
  refine ⟨m,?_,?_⟩
  · constructor
    · intro hp
      apply hm.2
      rcases hp with hp | hp
      · exact (show H.Adj y u from ⟨F.yu,hp⟩).reachable
      · exact hc.trans (show H.Adj c u from ⟨F.cu,hp⟩).reachable
    · constructor
      · rintro ⟨hp,hleg⟩ hm'
        have hu := hm.1 hm'
        rcases hp with hp | hp
        · have hg' : H.Adj t F.L.first := ⟨F.L.e₁,hleg⟩
          exact hnT (hu.trans ((show H.Adj u F.L.first from ⟨F.us,hp⟩).reachable.trans
            hg'.symm.reachable))
        · have hg' : H.Adj z F.W.first := ⟨F.W.e₁,by
            change F.W.selected T.col = q ∨ F.W.selected T.col = β
            rw [hg]
            exact hleg⟩
          exact hnZ (hu.trans ((show H.Adj u F.W.first from ⟨F.ur,hp⟩).reachable.trans
            hg'.symm.reachable))
      · intro hfalse
        cases hfalse
  · rw [← hstate]
    refine ⟨q,U,rightEq.trans (hg.trans leftEq.symm),
      rightOther.trans (hh.trans leftOther.symm),?_,rfl⟩
    intro a ha'
    exact hfull (Equiv.swap q β a)
      ((T.col.missing_kempeSwap q β a y c hc).1 ha')

end Main7A2.KiteOrbit
#print axioms Main7A2.KiteOrbit.Frame.real_step
