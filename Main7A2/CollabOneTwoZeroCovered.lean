import Main7A2.CollabOneTwoZeroEncoding
set_option maxHeartbeats 4000000
namespace Main7A2.Collab.OneTwoCertificates

theorem matrix0_mem (k : Nat) : matrix0 k∈tables0 := by
  unfold matrix0
  have h : k%9<tables0.length := by
    change k%9<9
    exact Nat.mod_lt _ (by decide)
  rw [getElem!_pos tables0 (k%9) h]
  exact List.getElem_mem h

/-- Every symmetric irreflexive four-regular matrix on the seven
residual labels has a part-preserving embedding in a checked table. -/
theorem zero_matrix_covered (a : Fin 7 → Fin 7 → Bool)
    (hs : ∀ i j, a i j=a j i) (hd : ∀ i, a i i=false)
    (hdeg : ∀ i, countTrue (a i)=4) :
    ∃ m∈tables0, ∃ p : Fin 7 ↪ Fin 16,
      (∀ i : Fin 7, i.val<3 → (p i).val<3) ∧
      (∀ i : Fin 7, i.val ≥ 3 → (p i).val ≥ 3 ∧ (p i).val < 7) ∧
      (∀ i j, a i j=true → digit m (p i) (p j)≠0) := by
  let r := rrCode a
  let x := rcCode a 0
  let y := rcCode a 1
  let z := rcCode a 2
  let c := ccCode a
  let k := witness0 (key0 r x y z c)
  let p := map0 k
  let m := matrix0 k
  have h := zero_code_covered r x y z c
    (encode0_row a hs hd hdeg 0) (encode0_row a hs hd hdeg 1)
    (encode0_row a hs hd hdeg 2) (encode0_clean a hs hd hdeg)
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
  refine ⟨m,matrix0_mem k,⟨p,hinj⟩,?_,?_,?_⟩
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
#print axioms Main7A2.Collab.OneTwoCertificates.zero_matrix_covered
