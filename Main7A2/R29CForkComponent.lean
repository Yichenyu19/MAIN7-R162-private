import Main7A2.R29CForkPhysicalFrame
open Main7 Finset Main7.ProperEdgeColouring
namespace Main7A2.ForkOrbit
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y u t z : V}
namespace Frame
variable (F : Frame G x y u t z)

noncomputable def componentMask {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (a b : C) (r : I) : Finset I := by
  classical
  exact univ.filter (fun i => (T.col.twoColour a b).Reachable (F.vertex r) (F.vertex i))

theorem mem_componentMask {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (a b : C) (r i : I) : i ∈ F.componentMask T a b r ↔
    (T.col.twoColour a b).Reachable (F.vertex r) (F.vertex i) := by
  classical
  simp [componentMask]

theorem edge_sound {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (E : I × I × C) (he : E ∈ (F.state T).edges) :
    ∃ f : (FanRoot G x y).Adj (F.vertex E.1) (F.vertex E.2.1),
      T.col.colour f = E.2.2 := by
  simp only [State.edges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact ⟨F.yu,rfl⟩
  · exact ⟨F.us,rfl⟩
  · exact ⟨F.ur,rfl⟩
  · exact ⟨F.L.e₁.symm,T.col.symmetric F.L.e₁.symm⟩
  · exact ⟨F.W.e₁.symm,T.col.symmetric F.W.e₁.symm⟩

theorem component_admissible {β : C} (T : AuditBetaPath.BetaTable G x y β)
    (hG : ¬ HasKColouring G 7) (a b : C) (hab : a ≠ b) (r : I) :
    (F.state T).Admissible a b r (F.componentMask T a b r) := by
  classical
  let H := T.col.twoColour a b
  let K := F.componentMask T a b r
  have mem (i : I) : i ∈ K ↔ H.Reachable (F.vertex r) (F.vertex i) :=
    F.mem_componentMask T a b r i
  have link {i j : I} (h : H.Reachable (F.vertex i) (F.vertex j)) : i ∈ K ↔ j ∈ K := by
    rw [mem,mem]
    exact ⟨fun hh => hh.trans h,fun hh => hh.trans h.symm⟩
  refine ⟨(mem r).2 .rfl,?_,?_,?_,?_⟩
  · intro h
    apply link
    change H.Reachable x y
    change β = a ∨ β = b at h
    rcases h with h | h
    · subst a
      have h' := AuditBetaPath.root_link T hG hab.symm
      have he : T.col.twoColour b β = H := by
        ext v w
        exact exists_congr (fun _ => or_comm)
      exact he ▸ h'
    · subst b
      exact AuditBetaPath.root_link T hG hab
  · intro E hE hpair
    obtain ⟨f,hf⟩ := F.edge_sound T E hE
    exact link (show H.Adj (F.vertex E.1) (F.vertex E.2.1) from ⟨f,hf.symm ▸ hpair⟩).reachable
  · intro i hi hk ha hb j hj
    have e := NearOrbit.isolated_of_two_missing T.col
      ((F.missing_exact T i a hk).1 ha) ((F.missing_exact T i b hk).1 hb)
      (((mem i).1 hi).symm.trans ((mem j).1 hj))
    exact Finset.mem_singleton.mpr (F.vertex_injective e)
  · let L := K.filter (fun v => known v ∧ (F.state T).endpoint a b v)
    change L.card ≤ 2
    by_contra hn
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    obtain ⟨j,hj,hji⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i} : Finset I).card < L.card by simp; omega)
    have hji' : j ≠ i := fun e => hji (Finset.mem_singleton.mpr e)
    obtain ⟨l,hl,hli⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset I).card < L.card by simp [hji'.symm]; omega)
    have hil : i ≠ l := fun e => hli (by simp [← e])
    have hjl : j ≠ l := fun e => hli (by simp [← e])
    obtain ⟨hiK,hiE⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjK,hjE⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlK,hlE⟩ := Finset.mem_filter.mp hl
    have ep {v : I} (hv : known v ∧ (F.state T).endpoint a b v) :
        ∃! w, H.Adj (F.vertex v) w := by
      have ha := F.missing_exact T v a hv.1
      have hb := F.missing_exact T v b hv.1
      rcases hv.2 with h | h
      · exact NearOrbit.endpoint_of_missing_present T.col (ha.1 h.1) (fun e => h.2 (hb.2 e))
      · exact NearOrbit.endpoint_of_present_missing T.col (fun e => h.1 (ha.2 e)) (hb.1 h.2)
    exact T.col.three_kempe_ends_separate
      (fun e => hji'.symm (F.vertex_injective e))
      (fun e => hil (F.vertex_injective e))
      (fun e => hjl (F.vertex_injective e))
      (ep hiE) (ep hjE) (ep hlE)
      (((mem i).1 hiK).symm.trans ((mem j).1 hjK))
      (((mem i).1 hiK).symm.trans ((mem l).1 hlK))

end Frame
end Main7A2.ForkOrbit
#print axioms Main7A2.ForkOrbit.Frame.component_admissible
