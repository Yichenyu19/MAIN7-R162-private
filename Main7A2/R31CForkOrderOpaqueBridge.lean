import Main7A2.R31CForkOrderAssemble
open Finset
namespace Main7A2.ForkOrbit
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] rows

theorem rank_eq_of_row (r : Row) (hr : r ∈ rows) : rank r.state = r.rank := by
  have hf : rows.find? (fun s => s.state == r.state) = some r :=
    find_of_unique rows r hr (fun s hs he => row_state_unique_linear s r hs hr he)
  change ((rows.find? (fun s => s.state == r.state)).map Row.rank).getD 0 = r.rank
  exact congrArg (fun o : Option Row => (o.map Row.rank).getD 0) hf

attribute [local irreducible] rank down

theorem fastOK_to_rowOK (r : Row) (hr : r ∈ rows) (hf : fastOK r) : rowOK r := by
  unfold fastOK at hf
  unfold rowOK
  rcases hf with h | ⟨hab,hw⟩
  · exact Or.inl h
  refine Or.inr ⟨hab,?_⟩
  intro K hK ha hv
  obtain ⟨hb,hd⟩ := hw K hK ha hv
  obtain ⟨s,hs,he,hlt⟩ := down_witness hd
  refine ⟨hb,?_,?_⟩
  · exact List.mem_map.mpr ⟨s,hs,he⟩
  · have hsRank : rank s.state = s.rank := rank_eq_of_row s hs
    have hrRank : rank r.state = r.rank := rank_eq_of_row r hr
    have hNextRank : rank (r.state.next r.A r.B K).repr = s.rank :=
      (congrArg rank he).symm.trans hsRank
    exact lt_of_le_of_lt (le_of_eq hNextRank) (hlt.trans_le (le_of_eq hrRank.symm))

/-- Turn a fast checker block into an ordinary checker block, using
only the proven index soundness and row-rank uniqueness. -/
theorem checkedFast_slice (l : List Row) (hs : ∀ r ∈ l, r ∈ rows)
    (h : l.all checkFast = true) : l.all (fun r => decide (rowOK r)) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact decide_eq_true (fastOK_to_rowOK r (hs r hr)
    (of_decide_eq_true ((List.all_eq_true.mp h) r hr)))

end Main7A2.ForkOrbit

#print axioms Main7A2.ForkOrbit.fastOK_to_rowOK
#print axioms Main7A2.ForkOrbit.checkedFast_slice
