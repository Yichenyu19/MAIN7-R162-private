import Main7A2.NearOrbitModel

open Main7 Finset Main7.ProperEdgeColouring Main7A2.AuditSpecial
namespace Main7A2.NearOrbit
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj] {same : Bool} {dz dt : ℕ}

theorem active_base (same : Bool) {i : I} (hi : i ≠ 5) : i ∈ active same := by
  cases same <;> simp [active,hi]

theorem active_z (same : Bool) : zIndex same ∈ active same := by
  cases same <;> decide

theorem active_zero (same : Bool) : (0:I) ∈ active same := active_base same (by decide)
theorem active_one (same : Bool) : (1:I) ∈ active same := active_base same (by decide)
theorem active_two (same : Bool) : (2:I) ∈ active same := active_base same (by decide)
theorem active_three (same : Bool) : (3:I) ∈ active same := active_base same (by decide)
theorem active_four (same : Bool) : (4:I) ∈ active same := active_base same (by decide)

structure Frame (G : SimpleGraph V) [DecidableRel G.Adj] (same : Bool) (dz dt : ℕ) where
  v : I → V
  inj : ∀ i ∈ active same, ∀ j ∈ active same, v i = v j → i = j
  root : G.Adj (v 0) (v 1)
  second : (FanRoot G (v 0) (v 1)).Adj (v 1) (v (zIndex same))
  first : (FanRoot G (v 0) (v 1)).Adj (v 1) (v 2)
  middle : (FanRoot G (v 0) (v 1)).Adj (v 2) (v 3)
  last : (FanRoot G (v 0) (v 1)).Adj (v 3) (v 4)
  hx : G.degree (v 0) = 3
  hy : G.degree (v 1) = 7
  hz : G.degree (v (zIndex same)) = dz
  ht : G.degree (v 4) = dt
  hzl : dz ≤ 5

namespace Frame
variable (F : Frame G same dz dt)

abbrev graph := FanRoot G (F.v 0) (F.v 1)

theorem ne {i j : I} (hi : i ∈ active same) (hj : j ∈ active same) (hn : i ≠ j) :
    F.v i ≠ F.v j := fun h => hn (F.inj i hi j hj h)

theorem z_ne_zero : F.v (zIndex same) ≠ F.v 0 :=
  F.ne (active_z same) (active_zero same) (by cases same <;> decide)
theorem z_ne_one : F.v (zIndex same) ≠ F.v 1 :=
  F.ne (active_z same) (active_one same) (by cases same <;> decide)

structure Realizes (φ : ProperEdgeColouring F.graph 7) (S : State) : Prop where
  missX : ∀ q, φ.Missing (F.v 0) q ↔ q ≠ S.b ∧ q ≠ S.g
  missY : ∀ q, φ.Missing (F.v 1) q ↔ q = S.b
  missZ : ∀ q, φ.Missing (F.v (zIndex same)) q ↔ q ∈ S.Z
  missT : ∀ q, φ.Missing (F.v 4) q ↔ q ∈ S.T
  colG : φ.colour F.second = S.g
  colC : φ.colour F.first = S.c
  colM : φ.colour F.middle = S.m
  colL : φ.colour F.last = S.l

theorem realized_valid (hc : SevenCritical G) {φ : ProperEdgeColouring F.graph 7}
    {S : State} (R : F.Realizes φ S) : S.Valid same dz dt := by
  classical
  have hb : φ.Missing (F.v 1) S.b := (R.missY _).2 rfl
  have hg : ¬ φ.Missing (F.v 1) S.g := fun h => h F.second R.colG
  have hbg : S.b ≠ S.g := fun h => hg (h ▸ hb)
  have hbc : S.b ≠ S.c := fun h => hb F.first (R.colC.trans h.symm)
  have hgc : S.g ≠ S.c := by
    intro h
    exact φ.proper F.second F.first (F.ne (active_z same) (active_two same)
      (by cases same <;> decide)) (R.colG.trans (h.trans R.colC.symm))
  have hcm : S.c ≠ S.m := by
    intro h
    exact φ.proper F.first.symm F.middle (F.ne (active_one same) (active_three same) (by decide))
      ((φ.symmetric F.first).symm.trans (R.colC.trans (h.trans R.colM.symm)))
  have hml : S.m ≠ S.l := by
    intro h
    exact φ.proper F.middle.symm F.last (F.ne (active_two same) (active_four same) (by decide))
      ((φ.symmetric F.middle).symm.trans (R.colM.trans (h.trans R.colL.symm)))
  have hgZ : S.g ∉ S.Z := fun h => ((R.missZ _).2 h) F.second.symm
    ((φ.symmetric F.second).symm.trans R.colG)
  have hlT : S.l ∉ S.T := fun h => ((R.missT _).2 h) F.last.symm
    ((φ.symmetric F.last).symm.trans R.colL)
  have hZ : φ.retainedMissing univ (F.v (zIndex same)) = S.Z := by
    ext q
    simpa [retainedMissing] using R.missZ q
  have hT : φ.retainedMissing univ (F.v 4) = S.T := by
    ext q
    simpa [retainedMissing] using R.missT q
  have hdz := φ.degree_add_fanMissing F.root (F.v (zIndex same))
  rw [F.hz,hZ,if_neg (fun h => h.elim F.z_ne_zero F.z_ne_one)] at hdz
  have hdt := φ.degree_add_fanMissing F.root (F.v 4)
  rw [F.ht,hT,if_neg (fun h => h.elim
    (F.ne (active_four same) (active_zero same) (by decide))
    (F.ne (active_four same) (active_one same) (by decide)))] at hdt
  refine ⟨hbg,hbc,hgc,hcm,hml,hgZ,hlT,by omega,by omega,?_⟩
  intro hs
  have hzi : zIndex same = 4 := by simp [zIndex,hs]
  constructor
  · rw [← hZ,← hT,hzi]
  · intro h
    have e : F.graph.Adj (F.v 1) (F.v 4) := hzi ▸ F.second
    have he : φ.colour e = S.g := by simpa [e,hzi] using R.colG
    exact φ.proper F.last.symm e.symm
      (F.ne (active_three same) (active_one same) (by decide))
      ((φ.symmetric F.last).symm.trans (R.colL.trans (h.trans
        (he.symm.trans (φ.symmetric e)))))

theorem exists_realized (hc : SevenCritical G) (φ : ProperEdgeColouring F.graph 7) :
    ∃ S : State, F.Realizes φ S := by
  obtain ⟨b,g,hbg,hY,hX⟩ := near_root_palettes hc F.root F.hx F.hy φ
  have hxg : ¬ φ.Missing (F.v 0) g := fun h => ((hX g).1 h).2 rfl
  have hyg : ¬ φ.Missing (F.v 1) g := fun h => hbg ((hY g).1 h).symm
  let S : State := ⟨b,g,φ.colour F.first,φ.colour F.middle,φ.colour F.last,
    φ.retainedMissing univ (F.v (zIndex same)),φ.retainedMissing univ (F.v 4)⟩
  refine ⟨S,⟨hX,hY,?_,?_,?_,rfl,rfl,rfl⟩⟩
  · intro q; simp [S,retainedMissing]
  · intro q; simp [S,retainedMissing]
  · exact second_low_stem_gamma hc F.root F.hx F.hy (by rw [F.hz]; exact F.hzl)
      F.z_ne_zero φ g hxg hyg F.second

theorem missing_sound {φ : ProperEdgeColouring F.graph 7} {S : State}
    (R : F.Realizes φ S) {i : I} {q : C} (h : S.missing same i q) :
    φ.Missing (F.v i) q := by
  unfold State.missing at h
  split at h
  · rename_i hi
    subst i
    exact (R.missX q).2 h
  · split at h
    · rename_i hi
      subst i
      exact (R.missY q).2 h
    · split at h
      · rename_i hi
        subst i
        exact (R.missZ q).2 h
      · split at h
        · rename_i hi
          subst i
          exact (R.missT q).2 h
        · exact False.elim h

theorem missing_exact {φ : ProperEdgeColouring F.graph 7} {S : State}
    (R : F.Realizes φ S) (hv : State.known same i) (hV : S.Valid same dz dt) :
    S.missing same i q ↔ φ.Missing (F.v i) q := by
  refine ⟨F.missing_sound R,?_⟩
  intro h
  rcases hv with rfl | rfl | rfl | rfl
  · simpa [State.missing] using (R.missX q).1 h
  · simpa [State.missing] using (R.missY q).1 h
  · by_cases hs : same = true
    · have hzi : zIndex same = 4 := by simp [zIndex,hs]
      have hZT := (hV.2.2.2.2.2.2.2.2.2 hs).1
      simp [State.missing,hzi,hZT,(R.missT q).1 h]
    · have hzi : zIndex same ≠ 4 := by cases same <;> simp_all [zIndex]
      simp [State.missing,hzi.symm,(R.missT q).1 h]
  · have h0 : zIndex same ≠ 0 := by cases same <;> decide
    have h1 : zIndex same ≠ 1 := by cases same <;> decide
    simp [State.missing,h0,h1,(R.missZ q).1 h]

theorem edge_sound {φ : ProperEdgeColouring F.graph 7} {S : State}
    (R : F.Realizes φ S) {i j : I} {q : C} (h : S.edge same i j q) :
    ∃ e : F.graph.Adj (F.v i) (F.v j), φ.colour e = q := by
  rcases h with h | h
  · simp only [State.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨F.second,R.colG⟩
    · exact ⟨F.first,R.colC⟩
    · exact ⟨F.middle,R.colM⟩
    · exact ⟨F.last,R.colL⟩
  · simp only [State.edges,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨F.second.symm,(φ.symmetric F.second).symm.trans R.colG⟩
    · exact ⟨F.first.symm,(φ.symmetric F.first).symm.trans R.colC⟩
    · exact ⟨F.middle.symm,(φ.symmetric F.middle).symm.trans R.colM⟩
    · exact ⟨F.last.symm,(φ.symmetric F.last).symm.trans R.colL⟩

end Frame
end Main7A2.NearOrbit
