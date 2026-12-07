import Main7A2.R30CForkRankDescent
import Main7A2.PhysicalDonor

open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : V}

namespace DonorPairs
set_option maxRecDepth 4000

/-- Physical RootCross, conditional only on the explicit finite row checks. -/
theorem r30c_rootCross_of_rows (A : DonorPairs G d I) (hc : SevenCritical G)
    (hrows : ∀ r ∈ ForkOrbit.rows, ForkOrbit.rowOK r) : A.RootCross := by
  classical
  intro r i j hir hjr hij U W hdu hdw φ hmissZ hmissT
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
  have hyu : (FanRoot G x y).Adj y d :=
    (fanRoot_adj_of_ne hdy hxd.symm hdy.ne).symm
  have hus : (FanRoot G x y).Adj d U.first :=
    fanRoot_adj_of_ne hdu hxd.symm hdy.ne
  have hur : (FanRoot G x y).Adj d W.first :=
    fanRoot_adj_of_ne hdw hxd.symm hdy.ne
  have hnd : [x,y,d,U.first,t,W.first,z].Nodup := by
    clear hrows
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true]
    have hxy' := hxy.ne
    have hxc'' := hxc.ne
    have hyd := hdy.ne.symm
    have hdU := hdu.ne
    have hdW := hdw.ne
    have htU := U.e₁.ne
    have hzW := W.e₁.ne
    tauto
  have hy7 := degree_two_parent_full hc (A.degree_two r) hxy.symm
  obtain ⟨β,T,hT⟩ := betaTable_of_root_degrees hc.no_seven_colour (A.legs r) hy7 φ
  let F : ForkOrbit.Frame G x y d t z :=
    ⟨hxy,U,W,hyu,hus,hur,hnd⟩
  have hz := (W.missing_iff φ _).1 hmissZ
  have ht := (U.missing_iff φ _).1 hmissT
  have hbad : (F.state T).Bad := by
    change U.selected T.col ≠ W.selected T.col ∧
      U.selected T.col ≠ W.other T.col ∧ W.selected T.col ≠ U.other T.col
    rw [hT]
    exact ⟨hz.1.symm,hz.2.symm,ht.2.symm⟩
  exact F.no_bad_of_rows hc.no_seven_colour hrows _ ⟨β,T,rfl⟩ hbad

end DonorPairs
end Main7A2
#print axioms Main7A2.DonorPairs.r30c_rootCross_of_rows
