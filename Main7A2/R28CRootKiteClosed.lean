import Main7A2.R28CKiteOrbitClosed
import Main7A2.PhysicalDonor

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V}

namespace DonorPairs

/-- The original physical RootKite rule, for every real deleted-edge
colour table and both choices of each nonroot leg. No residual
normalization, orbit, or external colouring assumption is present. -/
theorem r28c_rootKite (A : DonorPairs G d I) (hc : SevenCritical G) :
    A.RootKite := by
  classical
  intro r i j hdouble hir hjr hij U W hdu hdw φ heq hmiss
  let x := A.terminal r
  let y := (A.legs r).first
  let c := (A.legs r).second
  let t := A.terminal i
  let z := A.terminal j
  have hxy : G.Adj x y := (A.legs r).e₁
  have hxc : G.Adj x c := (A.legs r).e₂
  have htu : G.Adj t U.first := (fanRoot_adj_iff.mp U.e₁).1
  have hzw : G.Adj z W.first := (fanRoot_adj_iff.mp W.e₁).1
  have hxt : x ≠ t := fun h => hir (A.injective h.symm)
  have hxz : x ≠ z := fun h => hjr (A.injective h.symm)
  have htz : t ≠ z := fun h => hij (A.injective h)
  have hty : t ≠ y := A.terminal_ne_parent hc i r hxy
  have htc : t ≠ c := A.terminal_ne_parent hc i r hxc
  have hzy : z ≠ y := A.terminal_ne_parent hc j r hxy
  have hzc : z ≠ c := A.terminal_ne_parent hc j r hxc
  have hxU : x ≠ U.first := A.terminal_ne_parent hc r i htu
  have hxW : x ≠ W.first := A.terminal_ne_parent hc r j hzw
  have htW : t ≠ W.first := A.terminal_ne_parent hc i j hzw
  have hzU : z ≠ U.first := A.terminal_ne_parent hc j i htu
  have hyc : y ≠ c := (A.legs r).distinct
  have hyU : y ≠ U.first := A.parents_ne_of_index_ne hc hir.symm hxy htu
  have hyW : y ≠ W.first := A.parents_ne_of_index_ne hc hjr.symm hxy hzw
  have hcU : c ≠ U.first := A.parents_ne_of_index_ne hc hir.symm hxc htu
  have hcW : c ≠ W.first := A.parents_ne_of_index_ne hc hjr.symm hxc hzw
  have hUW : U.first ≠ W.first := A.parents_ne_of_index_ne hc hij htu hzw
  have hdy : G.Adj d y := A.sees_first r
  have hdc : G.Adj d c := hdouble
  have hxd : x ≠ d := by
    intro h
    have hxadj : G.Adj x U.first := h.symm ▸ hdu
    rcases (A.legs r).exhaustive U.first hxadj with he | he
    · exact hyU he.symm
    · exact hcU he.symm
  have htd : t ≠ d := by
    intro h
    exact hxt (degree_two_unique_parent_terminal hc (A.degree_two r) (A.degree_two i)
      hxy.symm (show G.Adj t y from h.symm ▸ hdy).symm)
  have hzd : z ≠ d := by
    intro h
    exact hxz (degree_two_unique_parent_terminal hc (A.degree_two r) (A.degree_two j)
      hxy.symm (h ▸ hdy).symm)
  have hxc' : (FanRoot G x y).Adj x c := fanRoot_spoke_iff.mpr ⟨hxc,hyc.symm⟩
  have hyu : (FanRoot G x y).Adj y d :=
    (fanRoot_adj_of_ne hdy hxd.symm hdy.ne).symm
  have hcu : (FanRoot G x y).Adj c d :=
    (fanRoot_adj_of_ne hdc hxd.symm hdy.ne).symm
  have hus : (FanRoot G x y).Adj d U.first :=
    fanRoot_adj_of_ne hdu hxd.symm hdy.ne
  have hur : (FanRoot G x y).Adj d W.first :=
    fanRoot_adj_of_ne hdw hxd.symm hdy.ne
  have hnd : [x,y,c,d,U.first,t,W.first,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true]
    have hxy' := hxy.ne
    have hxc'' := hxc.ne
    have hyd := hdy.ne.symm
    have hcd := hdc.ne.symm
    have hdU := hdu.ne
    have hdW := hdw.ne
    have htU := U.e₁.ne
    have hzW := W.e₁.ne
    tauto
  have hy7 := degree_two_parent_full hc (A.degree_two r) hxy.symm
  have hc7 := degree_two_parent_full hc (A.degree_two r) hxc.symm
  obtain ⟨β,T,hT⟩ := betaTable_of_root_degrees hc.no_seven_colour (A.legs r) hy7 φ
  have hfull : ∀ q, ¬ T.col.Missing c q := by
    intro q hq
    have hcount := T.col.degree_add_fanMissing hxy c
    rw [hc7,if_neg (fun h => h.elim hxc.ne.symm hyc.symm)] at hcount
    have hm : q ∈ T.col.retainedMissing univ c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩
    have hpos := Finset.card_pos.mpr ⟨q,hm⟩
    omega
  have hoth : W.other φ = U.other φ := by
    by_contra hn
    have hW : φ.Missing z (U.other φ) :=
      (W.missing_iff φ _).2 ⟨fun h => U.selected_ne_other φ (heq.trans h),hn⟩
    exact ((hmiss _).2 hW) U.e₂ rfl
  let F : KiteOrbit.Frame G x y c d t z :=
    ⟨hxy,hxc',U,W,hyu,hcu,hus,hur,hnd⟩
  have hselT : W.selected T.col = U.selected T.col := by rw [hT]; exact heq.symm
  have hothT : W.other T.col = U.other T.col := by rw [hT]; exact hoth
  exact F.impossible hc.no_seven_colour T hselT hothT hfull

end DonorPairs
end Main7A2
#print axioms Main7A2.DonorPairs.r28c_rootKite
