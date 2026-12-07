import Main7A2.CollabMinFourEqualityCoreLabels
import Main7A2.CollabOneTwoCertificateTransfer
open Main7 Finset Main7A2.AuditParity
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
namespace Main7A2.Collab
open SixDensityLocal OneTwoCertificates

def coreLabel10 (i : Fin 6) : Fin 16 := ⟨i.val,by omega⟩

theorem equalityAdj10_symm (p : List Nat) (i j : Fin 16) :
    equalityAdj10 p i j=equalityAdj10 p j i := by
  simp only [equalityAdj10,Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]

theorem equalityAdj10_core (p : List Nat) (f : Fin 6 → Fin 6)
    (hp : ∀ i : Fin 6, p[i.val]! = (f i).val) (i j : Fin 6)
    (hij : i≠j) (hfi : f i≠j) (hfj : f j≠i) :
    equalityAdj10 p (coreLabel10 i) (coreLabel10 j)=true := by
  have hne : i.val≠j.val := fun h => hij (Fin.ext h)
  have hmi : (f i).val≠j.val := fun h => hfi (Fin.ext h)
  have hmj : (f j).val≠i.val := fun h => hfj (Fin.ext h)
  by_cases h : i.val ≤ j.val
  · simp [equalityAdj10,coreLabel10,Nat.min_eq_left h,Nat.max_eq_right h,i.isLt,j.isLt,hne,hp i,hmi]
  · have h' : j.val ≤ i.val := by omega
    simp [equalityAdj10,coreLabel10,Nat.min_eq_right h',Nat.max_eq_left h',i.isLt,j.isLt,Ne.symm hne,hp j,hmj]

theorem equalityAdj10_first (p : List Nat) (i : Fin 6) (j : Fin 16)
    (hi : i.val<3) (hj : 6 ≤ j.val) (hj' : j.val<8) :
    equalityAdj10 p (coreLabel10 i) j=true := by
  have hle : i.val ≤ j.val := by omega
  simp [equalityAdj10,coreLabel10,Nat.min_eq_left hle,Nat.max_eq_right hle,hi,hj,hj']

theorem equalityAdj10_second (p : List Nat) (i : Fin 6) (j : Fin 16)
    (hi : 3 ≤ i.val) (hj : 8 ≤ j.val) (hj' : j.val<10) :
    equalityAdj10 p (coreLabel10 i) j=true := by
  have hle : i.val ≤ j.val := by omega
  simp [equalityAdj10,coreLabel10,Nat.min_eq_left hle,Nat.max_eq_right hle,hi,i.isLt,hj,hj']

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem min_four_equality_four_impossible (hc : SixCritical G)
    (hmin : ∀ v, 4≤G.degree v)
    (hbad : 2*edgeCount G-5*vertexCount (V:=V)≤2)
    (h4 : (degreeClass G 4).card=4) : False := by
  obtain ⟨h5,h6,hn⟩ := min_four_equality_four_no_fives hc hmin hbad h4
  obtain ⟨_,hex,_,_,_⟩ := six_density_four_residue_unconditional hc hmin (by omega)
  have heq : ((degreeVertices G 4).card:ℤ)=2*inducedExcess G 5 univ := by
    rw [hex]
    change ((degreeClass G 4).card:ℤ)=2*2
    omega
  obtain ⟨a,b,c,d,ha,hb,hc4,hd4,eab,ecd,hac,had,hbc,hbd,hA,hR,hS,habrow,hcdrow,hdis,hunion⟩ :=
    min_four_equality_partition hc hmin heq h4 h6
  let Q := degreeClass G 6
  obtain ⟨e,her,hes⟩ := split_six_equiv (FullRow G a) (FullRow G c) Q hR hS hdis hunion
  obtain ⟨f,hfix,hinv,hfEdge⟩ := core_missing_indices hc hmin heq h5 h6 e
  obtain ⟨m,hm,hm'⟩ := equality_cases_cover f hfix hinv
  have hdeg (i : Fin 6) : G.degree (e i:V)=6 := (mem_degreeClass G (e i:V) 6).1 (e i).property
  have hfirst (i : Fin 6) (h : (e i:V)∈FullRow G a) : i.val<3 := by
    by_contra h'
    exact disjoint_left.mp hdis h (hes i (by omega))
  have hsecond (i : Fin 6) (h : (e i:V)∈FullRow G c) : 3 ≤ i.val := by
    by_contra h'
    exact disjoint_left.mp hdis (her i (by omega)) h
  have huniq {x y z : V} (hx : G.degree x=4) (hy : G.degree y=4) (hz : G.degree z=4)
      (exy : G.Adj x y) (exz : G.Adj x z) : z=y := by
    obtain ⟨w,_,_,hw⟩ := min_four_equality_quartic_partner hc hmin heq hx
    exact (hw z exz (by omega)).trans (hw y exy (by omega)).symm
  have hcover (v : V) : (∃ i : Fin 6, (e i:V)=v) ∨ v=a ∨ v=b ∨ v=c ∨ v=d := by
    have hlo := hmin v
    have hhi := hc.degree_le_six v
    have hn5 : G.degree v≠5 := by
      intro h
      have hh := (mem_degreeClass G v 5).2 h
      rw [card_eq_zero.mp h5] at hh
      exact notMem_empty v hh
    by_cases hv : G.degree v=6
    · left
      refine ⟨e.symm ⟨v,(mem_degreeClass G v 6).2 hv⟩,?_⟩
      simp
    · right
      have h : v∈degreeClass G 4 := (mem_degreeClass G v 4).2 (by omega)
      rw [hA] at h
      simpa only [mem_insert,mem_singleton] using h
  let lab (v : V) : Fin 16 :=
    if hv : v∈Q then coreLabel10 (e.symm ⟨v,hv⟩)
    else if v=a then 6 else if v=b then 7 else if v=c then 8 else 9
  have lab_e (i : Fin 6) : lab (e i:V)=coreLabel10 i := by
    simp [lab,(e i).property]
  have hnQ (v : V) (hv : G.degree v=4) : v∉Q := by
    intro hh
    have := (mem_degreeClass G v 6).1 hh
    omega
  have lab_a : lab a=6 := by simp [lab,hnQ a ha]
  have lab_b : lab b=7 := by simp [lab,hnQ b hb,eab.ne.symm]
  have lab_c : lab c=8 := by simp [lab,hnQ c hc4,hac.symm,hbc.symm]
  have lab_d : lab d=9 := by simp [lab,hnQ d hd4,had.symm,hbd.symm,ecd.ne.symm]
  have hinj : Function.Injective lab := by
    intro u v h
    rcases hcover u with ⟨i,rfl⟩|rfl|rfl|rfl|rfl <;>
      rcases hcover v with ⟨j,rfl⟩|rfl|rfl|rfl|rfl
    · rw [lab_e,lab_e] at h
      have hh := congrArg (fun x : Fin 16 => x.val) h
      change i.val=j.val at hh
      exact congrArg (fun k : Fin 6 => (e k:V)) (Fin.ext hh)
    all_goals
      first
      | rfl
      | exfalso
        have hh := congrArg Fin.val h
        simp only [lab_e,lab_a,lab_b,lab_c,lab_d,coreLabel10] at hh
        omega
  apply hc.no_six_colour
  apply colour_of_matrix m.2 (equality_case_colour m hm) ⟨lab,hinj⟩
  intro u v E
  apply equality_case_edge m hm
  change equalityAdj10 m.1 (lab u) (lab v)=true
  rcases hcover u with ⟨i,rfl⟩|rfl|rfl|rfl|rfl <;>
    rcases hcover v with ⟨j,rfl⟩|rfl|rfl|rfl|rfl
  · rw [lab_e,lab_e]
    exact equalityAdj10_core m.1 f hm' i j (fun h => E.ne (congrArg (fun x : Fin 6 => (e x:V)) h)) (hfEdge i j E) (hfEdge j i E.symm)
  · rw [lab_e, lab_a]
    apply equalityAdj10_first
    · apply hfirst i
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E.symm, hdeg i⟩
    · decide
    · decide
  · rw [lab_e, lab_b]
    apply equalityAdj10_first
    · apply hfirst i
      rw [habrow]
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E.symm, hdeg i⟩
    · decide
    · decide
  · rw [lab_e, lab_c]
    apply equalityAdj10_second
    · apply hsecond i
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E.symm, hdeg i⟩
    · decide
    · decide
  · rw [lab_e, lab_d]
    apply equalityAdj10_second
    · apply hsecond i
      rw [hcdrow]
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E.symm, hdeg i⟩
    · decide
    · decide
  · rw [lab_a, lab_e]
    rw [equalityAdj10_symm]
    apply equalityAdj10_first
    · apply hfirst j
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E, hdeg j⟩
    · decide
    · decide
  · exact (E.ne rfl).elim
  · rw [lab_a,lab_b]
    rfl
  · exact (hbc.symm (huniq ha hb hc4 (eab) E)).elim
  · exact (hbd.symm (huniq ha hb hd4 (eab) E)).elim
  · rw [lab_b, lab_e]
    rw [equalityAdj10_symm]
    apply equalityAdj10_first
    · apply hfirst j
      rw [habrow]
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E, hdeg j⟩
    · decide
    · decide
  · rw [lab_b,lab_a]
    rfl
  · exact (E.ne rfl).elim
  · exact (hac.symm (huniq hb ha hc4 (eab.symm) E)).elim
  · exact (had.symm (huniq hb ha hd4 (eab.symm) E)).elim
  · rw [lab_c, lab_e]
    rw [equalityAdj10_symm]
    apply equalityAdj10_second
    · apply hsecond j
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E, hdeg j⟩
    · decide
    · decide
  · exact (had (huniq hc4 hd4 ha (ecd) E)).elim
  · exact (hbd (huniq hc4 hd4 hb (ecd) E)).elim
  · exact (E.ne rfl).elim
  · rw [lab_c,lab_d]
    rfl
  · rw [lab_d, lab_e]
    rw [equalityAdj10_symm]
    apply equalityAdj10_second
    · apply hsecond j
      rw [hcdrow]
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).2 E, hdeg j⟩
    · decide
    · decide
  · exact (hac (huniq hd4 hc4 ha (ecd.symm) E)).elim
  · exact (hbc (huniq hd4 hc4 hb (ecd.symm) E)).elim
  · rw [lab_d,lab_c]
    rfl
  · exact (E.ne rfl).elim

end Main7A2.Collab
#print axioms Main7A2.Collab.min_four_equality_four_impossible
