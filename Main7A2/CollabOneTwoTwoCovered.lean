import Main7A2.CollabOneTwoTwoCode
set_option maxHeartbeats 4000000
namespace Main7A2.Collab.OneTwoCertificates

theorem encode0_row2 (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (hdeg : ∀ i : Fin 3, countTrue (a (ri i))=4) (i : Fin 3) :
    rcCode a i ∈ rowChoices (rrCode a) i := by
  have h := hdeg i
  rw [countTrue_split7] at h
  have he : ∀ j : Fin 4, (rcCode a i).val.testBit j.val=a (ri i) (ci j) := by
    intro j
    have h := rcCode_exact a i j
    fin_cases i <;> exact h
  unfold rowChoices
  apply List.mem_filter.mpr
  refine ⟨by simp,?_⟩
  simp only [beq_iff_eq]
  rw [show rrBit (rrCode a) i=(fun j => a (ri i) (ri j)) from funext (rrCode_exact a hs hd i)]
  rw [show (fun j : Fin 4 => (rcCode a i).val.testBit j.val)=(fun j => a (ri i) (ci j)) from funext he]
  exact h


theorem encode2_clean (a : Fin 7 → Fin 7 → Bool) (hs : ∀ i j, a i j=a j i)
    (hd : ∀ i, a i i=false) (hdeg : ∀ j : Fin 4, countTrue (a (ci j))=2) :
    cleanValid2 (rcCode a 0) (rcCode a 1) (rcCode a 2) (ccCode a)=true := by
  unfold cleanValid2
  apply List.all_eq_true.mpr
  intro j _
  simp only [beq_iff_eq]
  have h := hdeg j
  rw [countTrue_split7] at h
  rw [show (fun i => rcBit (rcCode a 0) (rcCode a 1) (rcCode a 2) i j)=(fun i => a (ci j) (ri i)) from
    funext (fun i => (rcCode_exact a i j).trans (hs _ _))]
  rw [show ccBit (ccCode a) j=(fun i => a (ci j) (ci i)) from funext (ccCode_exact a hs hd j)]
  exact h


theorem matrix2_mem (k : Nat) : matrix2 k∈tables2 := by
  unfold matrix2
  have h : k%3<tables2.length := by
    change k%3<3
    exact Nat.mod_lt _ (by decide)
  rw [getElem!_pos tables2 (k%3) h]
  exact List.getElem_mem h

/-- Every symmetric irreflexive matrix with active degree four and clean degree two on the seven
residual labels has a part-preserving embedding in a checked table. -/
theorem two_matrix_covered (a : Fin 7 → Fin 7 → Bool)
    (hs : ∀ i j, a i j=a j i) (hd : ∀ i, a i i=false)
    (hdeg : ∀ i : Fin 3, countTrue (a (ri i))=4)
    (hclean : ∀ j : Fin 4, countTrue (a (ci j))=2) :
    ∃ m∈tables2, ∃ p : Fin 7 ↪ Fin 16,
      (∀ i : Fin 7, i.val<3 → (p i).val<3) ∧
      (∀ i : Fin 7, i.val ≥ 3 → (p i).val ≥ 3 ∧ (p i).val < 7) ∧
      (∀ i j, a i j=true → digit m (p i) (p j)≠0) := by
  let r := rrCode a
  let x := rcCode a 0
  let y := rcCode a 1
  let z := rcCode a 2
  let c := ccCode a
  let k := witness2 (key0 r x y z c)
  let p := map2 k
  let m := matrix2 k
  have h := two_code_covered r x y z c
    (encode0_row2 a hs hd hdeg 0) (encode0_row2 a hs hd hdeg 1)
    (encode0_row2 a hs hd hdeg 2) (encode2_clean a hs hd hclean)
  change (decide ((List.finRange 7).map p).Nodup &&
    (List.finRange 7).all (fun i =>
      ((i.val<3 && (p i).val<3) || (i.val>=3 && (p i).val>=3 && (p i).val<7)) &&
      (List.finRange 7).all (fun j => !residualAdj0 r x y z c i j || digit m (p i) (p j)!=0)))=true at h
  obtain ⟨hn,hrows⟩ := Bool.and_eq_true_iff.mp h
  have hn' := of_decide_eq_true hn
  have hinj : Function.Injective p := by
    intro i j he
    exact List.inj_on_of_nodup_map hn' (by simp) (by simp) he
  have hr (i : Fin 7) := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows i (by simp))).1
  have hrange (i : Fin 7) :
      (i.val<3 ∧ (p i).val<3) ∨
      (i.val ≥ 3 ∧ (p i).val ≥ 3 ∧ (p i).val < 7) := by
    simpa only [Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using hr i
  refine ⟨m,matrix2_mem k,⟨p,hinj⟩,?_,?_,?_⟩
  · intro i hi
    change (p i).val<3
    rcases hrange i with h|h <;> omega
  · intro i hi
    change (p i).val ≥ 3 ∧ (p i).val < 7
    rcases hrange i with h|h
    · omega
    · exact h.2
  · intro i j hij
    change digit m (p i) (p j)≠0
    have hrow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows i (by simp))).2
    have he := List.all_eq_true.mp hrow j (by simp)
    have ha : residualAdj0 r x y z c i j=true :=
      (encode0_exact a hs hd i j).trans hij
    simpa [ha] using he

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.two_matrix_covered
