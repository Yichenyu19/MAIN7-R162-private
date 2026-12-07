import Main7.Basic
open Finset Main7
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
namespace Main7A2.CrossGroupMixed
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- Counting the retained low rows: cubic owners have three legs and
the sole quartic owner has four. This proves the exact integer debt
bound without equality classification or assuming six-criticality. -/
theorem retained_owner_debt_capacity (A : Finset W) (N : W → Finset V)
    (x : W)
    (hsize : ∀ a∈A, (N a).card=3+(if a=x then 1 else 0))
    (hcap : ∀ q∈A.biUnion N, (A.filter (fun a => q∈N a)).card≤2)
    (hsmall : A.card≤4)
    (hprivate : x∉A → ∀ a∈A, ∃ q∈N a, ∀ b∈A, q∈N b → b=a) :
    2*A.card≤(A.biUnion N).card+(if x∈A then 1 else 0) := by
  classical
  let B := A.biUnion N
  let C := B.filter (fun q => (A.filter (fun a => q∈N a)).card=1)
  let t (q : V) := (A.filter (fun a => q∈N a)).card
  have hcount : (∑ a∈A,(N a).card) = ∑ q∈B,t q := by
    calc
      _ = ∑ a∈A,∑ q∈B,if q∈N a then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter]
        have he : B.filter (fun q => q∈N a)=N a := by
          ext q
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,ha,h⟩,h⟩⟩
        rw [he]
        simp
      _ = ∑ q∈B,∑ a∈A,if q∈N a then (1:ℕ) else 0 := by rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro q hq
        rw [← sum_filter]
        simp [t]
  by_cases hx : x∈A
  · have hs : (∑ a∈A,(N a).card)=3*A.card+1 := by
      rw [show (∑ a∈A,(N a).card)=(∑ a∈A,(3+(if a=x then 1 else 0):ℕ)) from
        sum_congr rfl hsize,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter]
      have he : A.filter (fun a => a=x)={x} := by
        ext a
        simp only [mem_filter,mem_singleton]
        exact ⟨And.right,fun h => h.symm ▸ ⟨hx,rfl⟩⟩
      rw [he]
      simp [mul_comm]
    have hu : (∑ q∈B,t q)≤2*B.card := by
      calc
        _ ≤ ∑ _q∈B,(2:ℕ) := sum_le_sum (fun q hq => hcap q hq)
        _ = _ := by simp [mul_comm]
    rw [hcount] at hs
    change 2*A.card≤B.card+(if x∈A then 1 else 0)
    rw [if_pos hx]
    omega
  · by_cases hA : A.Nonempty
    swap
    · have he : A=∅ := not_nonempty_iff_eq_empty.mp hA
      simp [he]
    have hchoose (a : W) (ha : a∈A) :
        ∃ q∈C, q∈N a ∧ ∀ b∈A, q∈N b → b=a := by
      obtain ⟨q,hqa,hp⟩ := hprivate hx a ha
      have hqB : q∈B := mem_biUnion.mpr ⟨a,ha,hqa⟩
      have he : A.filter (fun b => q∈N b)={a} := by
        ext b
        simp only [mem_filter,mem_singleton]
        exact ⟨fun h => hp b h.1 h.2,fun h => h.symm ▸ ⟨ha,hqa⟩⟩
      exact ⟨q,mem_filter.mpr ⟨hqB,by rw [he]; simp⟩,hqa,hp⟩
    obtain ⟨a0,ha0⟩ := hA
    let f (a : W) : V := if ha : a∈A then (hchoose a ha).choose else (hchoose a0 ha0).choose
    have hf (a : W) (ha : a∈A) :
        f a∈C ∧ f a∈N a ∧ ∀ b∈A, f a∈N b → b=a := by
      simp only [f,dif_pos ha]
      exact (hchoose a ha).choose_spec
    have hC : A.card≤C.card := by
      refine card_le_card_of_injOn f (fun a ha => (hf a ha).1) ?_
      intro a ha b hb he
      have hh := (hf b hb).2.1
      rw [← he] at hh
      exact ((hf a ha).2.2 b hb hh).symm
    have hsum : (∑ a∈A,(N a).card)=3*A.card := by
      calc
        _ = ∑ a∈A,(3:ℕ) := by
          apply sum_congr rfl
          intro a ha
          have hne : a≠x := fun he => hx (he ▸ ha)
          simp [hsize a ha,hne]
        _ = _ := by simp [mul_comm]
    have hu : (∑ q∈B,t q)+C.card≤2*B.card := by
      have hpoint (q : V) (hq : q∈B) :
          t q+(if q∈C then 1 else 0)≤2 := by
        by_cases hc : q∈C
        · have h1 : t q=1 := (mem_filter.mp hc).2
          simp [hc,h1]
        · simpa [hc] using hcap q hq
      have h := sum_le_sum (s:=B) hpoint
      rw [sum_add_distrib,← sum_filter] at h
      have he : B.filter (fun q => q∈C)=C := by
        ext q
        simp only [mem_filter]
        exact ⟨And.right,fun hq => ⟨(mem_filter.mp hq).1,hq⟩⟩
      rw [he] at h
      simpa [mul_comm] using h
    rw [hcount] at hsum
    change 2*A.card≤B.card+(if x∈A then 1 else 0)
    rw [if_neg hx]
    omega
end Main7A2.CrossGroupMixed
#print axioms Main7A2.CrossGroupMixed.retained_owner_debt_capacity
