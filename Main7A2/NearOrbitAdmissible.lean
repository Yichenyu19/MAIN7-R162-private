import Main7A2.NearOrbitFrame

open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditSpecial
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {same : Bool} {dz dt : ℕ}
namespace Frame
variable (F : Frame G same dz dt)

theorem twoColour_comm (φ : ProperEdgeColouring F.graph 7) (a b : C) :
    φ.twoColour a b = φ.twoColour b a := by
  ext u v
  constructor <;> rintro ⟨e,h | h⟩
  · exact ⟨e,Or.inr h⟩
  · exact ⟨e,Or.inl h⟩
  · exact ⟨e,Or.inr h⟩
  · exact ⟨e,Or.inl h⟩

noncomputable def componentMask (φ : ProperEdgeColouring F.graph 7)
    (a b : C) (r : I) : Finset I := by
  classical
  exact (active same).filter (fun i => (φ.twoColour a b).Reachable (F.v r) (F.v i))

theorem mem_componentMask (φ : ProperEdgeColouring F.graph 7) (a b : C)
    (r i : I) : i ∈ F.componentMask φ a b r ↔
    i ∈ active same ∧ (φ.twoColour a b).Reachable (F.v r) (F.v i) := by
  classical
  simp [componentMask]

theorem edge_active {S : State} {i j : I} {q : C} (h : S.edge same i j q) :
    i ∈ active same ∧ j ∈ active same := by
  rcases h with h | h <;>
    simp only [State.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  · rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact ⟨active_one same,active_z same⟩
    · exact ⟨active_one same,active_two same⟩
    · exact ⟨active_two same,active_three same⟩
    · exact ⟨active_three same,active_four same⟩
  · rcases h with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact ⟨active_z same,active_one same⟩
    · exact ⟨active_two same,active_one same⟩
    · exact ⟨active_three same,active_two same⟩
    · exact ⟨active_four same,active_three same⟩

theorem component_admissible (hc : SevenCritical G)
    {φ : ProperEdgeColouring F.graph 7} {S : State} (R : F.Realizes φ S)
    (a b : C) {r : I} (hr : r ∈ active same) :
    S.Admissible same a b r (F.componentMask φ a b r) := by
  classical
  let H := φ.twoColour a b
  let K := F.componentMask φ a b r
  have hV := F.realized_valid hc R
  have mem (i : I) : i ∈ K ↔ i ∈ active same ∧ H.Reachable (F.v r) (F.v i) :=
    F.mem_componentMask φ a b r i
  have link {i j : I} (hi : i ∈ active same) (hj : j ∈ active same)
      (h : H.Reachable (F.v i) (F.v j)) : i ∈ K ↔ j ∈ K := by
    rw [mem,mem]
    exact ⟨fun hh => ⟨hj,hh.2.trans h⟩,fun hh => ⟨hi,hh.2.trans h.symm⟩⟩
  have hGx : ¬ φ.Missing (F.v 0) S.g := fun h => ((R.missX _).1 h).2 rfl
  have hGy : ¬ φ.Missing (F.v 1) S.g := fun h => h F.second R.colG
  refine ⟨fun i hi => ((mem i).1 hi).1,(mem r).2 ⟨hr,.rfl⟩,?_,?_,?_,?_,?_,?_⟩
  · intro i j q e hq
    obtain ⟨f,hf⟩ := F.edge_sound R e
    obtain ⟨hi,hj⟩ := edge_active e
    exact link hi hj (show H.Adj (F.v i) (F.v j) from ⟨f,hf.symm ▸ hq⟩).reachable
  · intro q hqb hqg hab
    have hq := (R.missX q).2 ⟨hqb,hqg⟩
    have hb := (R.missY S.b).2 rfl
    have h := φ.reachable_missing_of_uncolourable hc.no_seven_colour q S.b hq hb
    apply link (active_zero same) (active_one same)
    rcases hab with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
    · simpa [H,ha,hb'] using h
    · simpa [H,ha,hb',F.twoColour_comm φ S.b q] using h
  · intro q hq hab
    have hzq := (R.missZ q).2 hq
    have hzlow : G.degree (F.v (zIndex same)) ≤ 5 := by rw [F.hz]; exact F.hzl
    have h (i : I) (hi : i = 0 ∨ i = 1) (hm : φ.Missing (F.v i) q) :
        (φ.twoColour q S.g).Reachable (F.v (zIndex same)) (F.v i) :=
      second_low_stem_link hc F.root F.hx F.hy hzlow F.z_ne_zero
        φ S.g q hGx hGy F.second hzq (hi.imp (congrArg F.v) (congrArg F.v)) hm
    by_cases hqb : q = S.b
    · simp only [hqb,ite_true] at *
      have hlink := h 1 (Or.inr rfl) ((R.missY S.b).2 rfl)
      apply link (active_z same) (active_one same)
      rcases hab with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
      · simpa [H,ha,hb'] using hlink
      · simpa [H,ha,hb',F.twoColour_comm φ S.g S.b] using hlink
    · have hqg : q ≠ S.g := fun hh => hV.2.2.2.2.2.1 (hh ▸ hq)
      have hlink := h 0 (Or.inl rfl) ((R.missX q).2 ⟨hqb,hqg⟩)
      simp only [hqb,ite_false]
      apply link (active_z same) (active_zero same)
      rcases hab with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
      · simpa [H,ha,hb'] using hlink
      · simpa [H,ha,hb',F.twoColour_comm φ S.g q] using hlink
  · intro i hi hma hmb j hj
    obtain ⟨hia,hri⟩ := (mem i).1 hi
    obtain ⟨hja,hrj⟩ := (mem j).1 hj
    have h := isolated_of_two_missing φ (F.missing_sound R hma)
      (F.missing_sound R hmb) (hri.symm.trans hrj)
    exact F.inj j hja i hia h
  · intro i hi j hj l hl hij hil hjl ei ej el
    obtain ⟨hia,hri⟩ := (mem i).1 hi
    obtain ⟨hja,hrj⟩ := (mem j).1 hj
    obtain ⟨hla,hrl⟩ := (mem l).1 hl
    have ep {u : I} (eu : S.endpt same a b u) :
        ∃! w, H.Adj (F.v u) w := by
      have ha := F.missing_exact R eu.1 hV (q:=a)
      have hb := F.missing_exact R eu.1 hV (q:=b)
      rcases eu.2 with h | h
      · exact endpoint_of_missing_present φ (ha.1 h.1) (fun e => h.2 (hb.2 e))
      · exact endpoint_of_present_missing φ (fun e => h.1 (ha.2 e)) (hb.1 h.2)
    exact φ.three_kempe_ends_separate (F.ne hia hja hij) (F.ne hia hla hil)
      (F.ne hja hla hjl) (ep ei) (ep ej) (ep el) (hri.symm.trans hrj) (hri.symm.trans hrl)
  · intro U hU hsat hex j hj
    obtain ⟨i,hi,hiU⟩ := hex
    let B : Set V := {v | ∃ p ∈ U, F.v p = v}
    have slots : ∀ u ∈ B, ∀ c, c = a ∨ c = b →
        φ.Missing u c ∨ ∃ v ∈ B, ∃ e : F.graph.Adj u v, φ.colour e = c := by
      intro u hu c hc'
      obtain ⟨p,hp,rfl⟩ := hu
      rcases hsat p hp c hc' with hm | ⟨q,hq,e⟩
      · exact Or.inl (F.missing_sound R hm)
      · obtain ⟨f,hf⟩ := F.edge_sound R e
        exact Or.inr ⟨F.v q,⟨q,hq,rfl⟩,f,hf⟩
    have hreach : H.Reachable (F.v i) (F.v j) :=
      ((mem i).1 hi).2.symm.trans ((mem j).1 hj).2
    obtain ⟨p,hp,he⟩ := reachable_of_closed_slots φ a b B slots
      (show F.v i ∈ B from ⟨i,hiU,rfl⟩) hreach
    have he' := F.inj p (hU hp) j ((mem j).1 hj).1 he
    exact he' ▸ hp

end Frame
end Main7A2.NearOrbit
