import Main7A2.CrossGroupMixedOwnerCapacity
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Actual integer support condition of R92, stated using the original
finite graph rather than importing the old certificate-heavy modules. -/
theorem actual_capacity_light (x : V) (hx : H.degree x=4)
    (hdeg : ∀ v, 3≤H.degree v ∧ H.degree v≤6)
    (hfour : ∀ v, H.degree v=4 → v=x)
    (hthree : (univ.filter (fun v : V => H.degree v=3)).card≤3)
    (hfull : ∀ v, H.degree v≤4 → ∀ q, H.Adj v q → H.degree q=6)
    (hcap : ∀ q, H.degree q=6 →
      ((univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q)).card≤2)
    (hprivate : ∀ v, H.degree v=3 → ∃ q, H.degree q=6 ∧ H.Adj v q ∧
      ∀ w, H.degree w=3 → H.Adj q w → w=v)
    (X : Finset V) (hX : Disjoint X (univ.filter (fun v : V => H.degree v=6))) :
    (∑ v∈X, (5-(H.degree v:ℤ))) ≤
      (((univ.filter (fun v : V => H.degree v=6)).filter
        (fun q => ∃ v∈X, H.Adj q v)).card:ℤ) := by
  classical
  let Q := univ.filter (fun v : V => H.degree v=6)
  let A := X.filter (fun v => H.degree v≤4)
  let N (v : V) := Q.filter (H.Adj v)
  let B := A.biUnion N
  let S := Q.filter (fun q => ∃ v∈X, H.Adj q v)
  have hAX : A⊆X := filter_subset _ _
  have hA3 (a : V) (ha : a∈A) (hne : a≠x) : H.degree a=3 := by
    have hl := (mem_filter.mp ha).2
    have hd := hdeg a
    have hn : H.degree a≠4 := fun h => hne (hfour a h)
    omega
  have hsmall : A.card≤4 := by
    let T := univ.filter (fun v : V => H.degree v=3)
    have hs : A⊆insert x T := by
      intro a ha
      by_cases he : a=x
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hA3 a ha he⟩))
    have hnx : x∉T := by simp [T,hx]
    have hh := card_le_card hs
    rw [card_insert_of_notMem hnx] at hh
    change T.card≤3 at hthree
    omega
  have hsize (a : V) (ha : a∈A) : (N a).card=3+(if a=x then 1 else 0) := by
    have he : N a=H.neighborFinset a := by
      ext q
      simp only [N,Q,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
      exact ⟨And.right,fun e => ⟨hfull a (mem_filter.mp ha).2 q e,e⟩⟩
    rw [he,H.card_neighborFinset_eq_degree]
    by_cases h : a=x
    · subst a
      simp [hx]
    · simp [h,hA3 a ha h]
  have hc (q : V) (hq : q∈B) : (A.filter (fun a => q∈N a)).card≤2 := by
    obtain ⟨a,ha,haq⟩ := mem_biUnion.mp hq
    have hq6 := (mem_filter.mp (mem_filter.mp haq).1).2
    have hs : A.filter (fun a => q∈N a)⊆
        (univ.filter (fun v : V => H.degree v≤4)).filter (H.Adj q) := by
      intro b hb
      obtain ⟨hbA,hbN⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hbA).2⟩,
        (mem_filter.mp hbN).2.symm⟩
    exact (card_le_card hs).trans (hcap q hq6)
  have hp (hn : x∉A) (a : V) (ha : a∈A) :
      ∃ q∈N a, ∀ b∈A, q∈N b → b=a := by
    have hne : a≠x := fun h => hn (h ▸ ha)
    obtain ⟨q,hq,e,hp⟩ := hprivate a (hA3 a ha hne)
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hq⟩,e⟩,
      fun b hb hqN => hp b (hA3 b hb (fun h => hn (h ▸ hb))) (mem_filter.mp hqN).2.symm⟩
  have hbudget := retained_owner_debt_capacity A N x hsize hc hsmall hp
  have hBS : B⊆S := by
    intro q hq
    obtain ⟨a,ha,hqa⟩ := mem_biUnion.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp hqa).1,a,hAX ha,(mem_filter.mp hqa).2.symm⟩
  have hbc := card_le_card hBS
  have hxx : x∈A ↔ x∈X := by simp [A,hx]
  have hdebt : (∑ v∈X,(5-(H.degree v:ℤ))) =
      2*(A.card:ℤ)-(if x∈X then 1 else 0) := by
    calc
      _ = ∑ v∈X,((if v∈A then (2:ℤ) else 0)-(if v=x then 1 else 0)) := by
        apply sum_congr rfl
        intro v hv
        have hd := hdeg v
        have hn6 : H.degree v≠6 := fun h =>
          disjoint_left.mp hX hv (mem_filter.mpr ⟨mem_univ _,h⟩)
        by_cases he : v=x
        · subst v
          simp [A,hv,hx]
        · have hn4 : H.degree v≠4 := fun h => he (hfour v h)
          by_cases hle : H.degree v≤4 <;> simp [A,hv,he,hle] <;> omega
      _ = _ := by
        rw [sum_sub_distrib,← sum_filter,← sum_filter]
        have he : X.filter (fun v => v∈A)=A := by
          ext v
          simp only [mem_filter]
          exact ⟨And.right,fun h => ⟨hAX h,h⟩⟩
        rw [he]
        have he' : X.filter (fun v => v=x)=if x∈X then {x} else ∅ := by
          ext v
          by_cases hv : v=x <;> by_cases h : x∈X <;> simp_all
        rw [he']
        by_cases h : x∈X <;> simp [h,mul_comm]
  rw [hdebt]
  change 2*(A.card:ℤ)-(if x∈X then 1 else 0)≤(S.card:ℤ)
  change 2*A.card≤B.card+(if x∈A then 1 else 0) at hbudget
  by_cases h : x∈X
  · have hA : x∈A := hxx.mpr h
    simp [hA] at hbudget
    simp [h]
    omega
  · have hA : x∉A := fun he => h (hxx.mp he)
    simp [hA] at hbudget
    simp [h]
    omega

end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.actual_capacity_light
