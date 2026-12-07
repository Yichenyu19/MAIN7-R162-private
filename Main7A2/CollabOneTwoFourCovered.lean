import Main7A2.CollabOneTwoFourCheck
import Main7A2.CollabOneTwoFourPopulation
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Main7A2.Collab.OneTwoCertificates

theorem matrix4_mem (k : Nat) : matrix4 k∈tables4 := by
  unfold matrix4
  have h : k%76<tables4.length := by
    change k%76<76
    exact Nat.mod_lt _ (by decide)
  rw [getElem!_pos tables4 (k%76) h]
  exact List.getElem_mem h

/-- The exact sorted row model embeds in one of the 76 checked colour tables. -/
theorem four_sorted_embedding (t : Fin 3) (r : RRows4) (w : WRows4)
    (hr : r∈rowsR4 t) (hw : w∈rowsW4 t) (hc : cleanValid4 t r w=true) :
    ∃ m∈tables4, ∃ p : Fin 11 ↪ Fin 16,
      (∀ i : Fin 11, i.val<3 → (p i).val<3) ∧
      (∀ i : Fin 11, i.val ≥ 3 → i.val<7 → (p i).val ≥ 3 ∧ (p i).val<7) ∧
      (∀ i : Fin 11, i.val ≥ 7 → (p i).val ≥ 7 ∧ (p i).val<11) ∧
      (∀ i j, residualAdj4 t r w i j=true → digit m (p i) (p j)≠0) := by
  let k := witness4 t (key4 r w)
  let p := map4 k
  let m := matrix4 k
  have h := four_code_covered t r w hr hw hc
  change (decide ((List.finRange 11).map p).Nodup &&
    (List.finRange 11).all (fun i =>
      ((i.val<3 && (p i).val<3) || (i.val>=3 && i.val<7 && (p i).val>=3 && (p i).val<7) ||
        (i.val>=7 && (p i).val>=7 && (p i).val<11)) &&
      (List.finRange 11).all (fun j => !residualAdj4 t r w i j || digit m (p i) (p j) != 0)))=true at h
  obtain ⟨hn,hrows⟩ := Bool.and_eq_true_iff.mp h
  have hn' := of_decide_eq_true hn
  have hinj : Function.Injective p := by
    intro i j he
    exact List.inj_on_of_nodup_map hn' (by simp) (by simp) he
  have hrr (i : Fin 11) := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows i (by simp))).1
  have hrange (i : Fin 11) :
      ((i.val<3 ∧ (p i).val<3) ∨
        (i.val ≥ 3 ∧ i.val<7 ∧ (p i).val ≥ 3 ∧ (p i).val<7)) ∨
        (i.val ≥ 7 ∧ (p i).val ≥ 7 ∧ (p i).val<11) := by
    simpa only [Bool.or_eq_true_iff,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] using hrr i
  refine ⟨m,matrix4_mem k,⟨p,hinj⟩,?_,?_,?_,?_⟩
  · intro i hi
    change (p i).val<3
    rcases hrange i with (h|h)|h <;> omega
  · intro i hi hj
    change (p i).val ≥ 3 ∧ (p i).val<7
    rcases hrange i with (h|h)|h
    · omega
    · exact h.2.2
    · omega
  · intro i hi
    change (p i).val ≥ 7 ∧ (p i).val<11
    rcases hrange i with (h|h)|h
    · omega
    · omega
    · exact h.2
  · intro i j hij
    change digit m (p i) (p j)≠0
    have hrow := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hrows i (by simp))).2
    have he := List.all_eq_true.mp hrow j (by simp)
    simpa [hij] using he

end Main7A2.Collab.OneTwoCertificates
#print axioms Main7A2.Collab.OneTwoCertificates.four_sorted_embedding
